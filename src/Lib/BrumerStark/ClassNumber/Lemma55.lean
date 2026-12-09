module

public import Lib.BrumerStark.ClassNumber.SigmaEll
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.ClassNumber.ChiComponent
import Lib.BrumerStark.ClassNumber.FixedField
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.ClassNumber.UnitsCM
import Lib.BrumerStark.Ribet.RingBridge
import Lib.BrumerStark.Selmer.PlaceLatticeInjective
import Lib.BrumerStark.Selmer.PresentationMap
import Lib.BrumerStark.Selmer.ToRayDual
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Dasgupta–Kakde Lemma 5.5: Vanishing of `Y_{H, Sig_ℓ}` Modulo `N_I`

Formalizes Dasgupta–Kakde (2023), Lemma 5.5:

* `chiComponentModNorm O G G' χ I`: the quotient `R_I = O[G]_χ / (N_I)` of `chiComponent O G G' χ`
  by the norm element `N_I = ∑_{σ ∈ I} σ`.
* `selmerDepletion_sigmaEll_chiComponent_bijective`: `R ⊗ Sel_{Sram}^T(H) ≃ R ⊗ Sel_{Sig_ℓ}^T(H)`
  (via vanishing of `(Y_{H, Sram \ Sig_ℓ})_R`).
* `placeLattice_sub_conj_mem_norm_smul_selmer`: integral form of DK Claim (70) & eq. (71),
  showing `placeLatticeToSelmer ([w] - [c • w]) ∈ N_I • Sel_{Sig_ℓ}^T(H)` for every prime `w` of
  `H` lying over `Sig_ℓ`, whenever `I ≠ ⊥` is an `ℓ`-subgroup contained in every inertia group
  above `Sig_ℓ`.
* `selmerToRayDualT_chiComponentModNorm_bijective` (DK Lemma 5.5):
  `R_I ⊗ Sel_{Sram}^T(H) ≃ R_I ⊗ Cl^T(H)^∨`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- The norm ideal `(N_I)` in `chiComponent O G G' χ`. -/
abbrev chiComponentNormIdeal (O G : Type) [CommRing O] [CommGroup G] [Finite G]
    (G' : Subgroup G) (χ : G' →* Oˣ) (I : Subgroup G) : Ideal (chiComponent O G G' χ) :=
  letI : Fintype I := Fintype.ofFinite I
  Ideal.span
    ({algebraMap (MonoidAlgebra ℤ G) (chiComponent O G G' χ)
        (TauCeti.subgroupCharSum (1 : G →* ℤ) I)} : Set (chiComponent O G G' χ))

/-- The norm quotient `R_I = O[G]_χ / (N_I)` of `chiComponent O G G' χ` by
`N_I = ∑_{σ ∈ I} σ` (DK Lemma 5.5 & Lemma 5.7, `bs-refs/dk.txt` L1864, L2046). -/
abbrev chiComponentModNorm (O G : Type) [CommRing O] [CommGroup G] [Finite G]
    (G' : Subgroup G) (χ : G' →* Oˣ) (I : Subgroup G) : Type :=
  chiComponent O G G' χ ⧸ chiComponentNormIdeal O G G' χ I

section Lemma55

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private lemma disjoint_sram_T (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F H Sram) : Disjoint Sram D.T :=
  Finset.disjoint_left.mpr fun v hvS hvT ↦ D.hT_ℓ v hvT (by_contra fun hnot ↦ (hSram v).mp hvS (D.hram v hnot))

private lemma cmConjAut_ne_one : cmConjAut F H ≠ 1 := fun h ↦ by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace H)); exact (InfinitePlace.isComplex_iff.mp (NumberField.IsTotallyComplex.isComplex w)) (NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ by change (starRingEnd ℂ) (w.embedding x) = w.embedding x; rw [← NumberField.IsCMField.complexEmbedding_complexConj H w.embedding x]; exact congrArg w.embedding (congrArg (fun σ : H ≃ₐ[F] H ↦ σ x) h)))

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma not_mem_support_of_disjoint {S T : Finset (HeightOneSpectrum (𝓞 F))} (hST : Disjoint S T) {w : HeightOneSpectrum (𝓞 H)} (hwS : w.under (𝓞 F) ∈ S) : w ∉ (smoothingModulusT F H T).support := by
  classical
  intro hwT; rw [Modulus.mem_support_iff] at hwT
  have hdv : ∀ U : Finset (HeightOneSpectrum (𝓞 F)), ∏ v' ∈ U, rayIdeal F H v' ≤ w.asIdeal → ∃ v' ∈ U, rayIdeal F H v' ≤ w.asIdeal := fun U ↦ by
    induction U using Finset.induction_on with
    | empty => intro hle; exact False.elim (w.isPrime.ne_top (top_le_iff.mp (by simpa [Ideal.one_eq_top] using hle)))
    | @insert v₀ T₀ hv₀ ih => intro hle; rw [Finset.prod_insert hv₀] at hle; by_cases h1 : rayIdeal F H v₀ ≤ w.asIdeal; { exact ⟨v₀, Finset.mem_insert_self _ _, h1⟩ }; by_cases h2 : ∏ v' ∈ T₀, rayIdeal F H v' ≤ w.asIdeal; { obtain ⟨v', hv', hv'le⟩ := ih h2; exact ⟨v', Finset.mem_insert_of_mem hv', hv'le⟩ }; obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp h1; obtain ⟨b, hb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp h2; exact False.elim ((w.isPrime.mem_or_mem (hle (Ideal.mul_mem_mul ha hb))).elim haP hbP)
  obtain ⟨v', hv'T, hdv'⟩ := hdv T (Ideal.dvd_iff_le.mp hwT); exact Finset.disjoint_left.mp hST hwS (HeightOneSpectrum.ext ((v'.isPrime.isMaximal v'.ne_bot).eq_of_le (w.under (𝓞 F)).isPrime.ne_top (Ideal.map_le_iff_le_comap.mp hdv')) ▸ hv'T)

private lemma algebra_minusGroupRing_chiComponent (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    (hℓ_odd : ℓ ≠ 2) (G' : Subgroup (H ≃ₐ[F] H)) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k) (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) :
    let hcG' := Ribet.cmConjAut_mem_G' hℓ_odd hG'_index; let R₀ := minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H); let R := chiComponent O (H ≃ₐ[F] H) G' χ; letI : Algebra R₀ R := (minusGroupRingToChi hcG' χ hχ_odd).toRingHom.toAlgebra
    IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₀ R := by
  intro hcG' R₀ R; let _ : Algebra R₀ R := (minusGroupRingToChi hcG' χ hχ_odd).toRingHom.toAlgebra; refine IsScalarTower.of_algebraMap_eq fun z ↦ ?_
  rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra O (H ≃ₐ[F] H)) R₀, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra O (H ≃ₐ[F] H)) R]; rfl

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] [IsAbelianGalois F H] in
private lemma mem_pa_iff {S : Finset (HeightOneSpectrum (𝓞 F))} (w : HeightOneSpectrum (𝓞 H)) : w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))) ↔ w.under (𝓞 F) ∈ S := by simp

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma under_smul_pa {S : Finset (HeightOneSpectrum (𝓞 F))} (σ : H ≃ₐ[F] H) (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _))) : (σ • w).1.under (𝓞 F) = w.1.under (𝓞 F) := by
  apply HeightOneSpectrum.ext; ext x; rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, Ideal.mem_comap, val_smul_primesAbove, asIdeal_actPlace, Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective]
  have hf : ∀ y : 𝓞 F, (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (algebraMap (𝓞 F) (𝓞 H) y) = algebraMap (𝓞 F) (𝓞 H) y := fun y ↦ RingOfIntegers.ext (σ.commutes (y : F))
  exact ⟨fun ⟨_, hz, heq⟩ ↦ (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective (heq.trans (hf x).symm) ▸ hz, fun hx ↦ ⟨_, hx, hf x⟩⟩

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private def plMap {U V : Finset (HeightOneSpectrum (𝓞 F))} (b : PlacesAbove F H ∅ U → MonoidAlgebra ℤ (PlacesAbove F H ∅ V)) (hb : ∀ (g : H ≃ₐ[F] H) x, b (g • x) = Representation.ofMulAction ℤ (H ≃ₐ[F] H) _ g (b x)) :
    placeLatticeModule F H ∅ U →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ V :=
  let G := H ≃ₐ[F] H; let eU := (Representation.ofMulAction ℤ G _).asModuleEquiv; let eV := (Representation.ofMulAction ℤ G _).asModuleEquiv; let fRaw := (Finsupp.linearCombination ℤ b).toAddMonoidHom.comp (MonoidAlgebra.coeffAddEquiv : MonoidAlgebra ℤ _ ≃+ (_ →₀ ℤ)).toAddMonoidHom
  { toFun := fun x ↦ eV.symm (fRaw (eU x)), map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun r x ↦ by
      induction r using MonoidAlgebra.induction_on with
      | of g => rw [RingHom.id_apply]; apply eV.injective; rw [eV.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul, eV.apply_symm_apply]; induction eU x using MonoidAlgebra.induction_linear with | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂] | single p _ => have hs : ∀ q k, fRaw (MonoidAlgebra.single q k) = k • b q := (fun q k ↦ by change Finsupp.linearCombination ℤ b (Finsupp.single q k) = _; rw [Finsupp.linearCombination_single]); rw [Representation.ofMulAction_single, hs, hs, map_zsmul, hb g p]
      | add _ _ ha hb' => rw [RingHom.id_apply] at ha hb' ⊢; rw [add_smul, map_add, map_add, map_add, ha, hb', add_smul]
      | smul _ _ ha => rw [RingHom.id_apply] at ha ⊢; rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc] }

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma plMap_single {U V : Finset (HeightOneSpectrum (𝓞 F))} (b : PlacesAbove F H ∅ U → MonoidAlgebra ℤ (PlacesAbove F H ∅ V)) hb w :
    plMap F H b hb ((Representation.ofMulAction ℤ _ _).asModuleEquiv.symm (MonoidAlgebra.single w 1)) = (Representation.ofMulAction ℤ _ _).asModuleEquiv.symm (b w) := by
  apply (Representation.ofMulAction ℤ _ _).asModuleEquiv.injective; change Finsupp.linearCombination ℤ b (Finsupp.single w 1) = _; rw [Finsupp.linearCombination_single, one_zsmul, LinearEquiv.apply_symm_apply]

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private def plIncl {U V : Finset (HeightOneSpectrum (𝓞 F))} (hUV : U ⊆ V) : placeLatticeModule F H ∅ U →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ V :=
  plMap F H (Sum.elim (fun ⟨_, hw⟩ ↦ False.elim (by simp [infPlacesAbove] at hw)) (fun w ↦ MonoidAlgebra.single (Sum.inr ⟨w.1, (mem_pa_iff F H _).mpr (hUV ((mem_pa_iff F H _).mp w.2))⟩) 1)) fun g p ↦ by
    rcases p with ⟨_, hw⟩ | w; { simp [infPlacesAbove] at hw }; change Sum.elim _ _ (Sum.inr (g • w)) = _; rw [Sum.elim_inr, Sum.elim_inr, Representation.ofMulAction_single]; let u : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) ↑V) := ⟨w.1, (mem_pa_iff F H _).mpr (hUV ((mem_pa_iff F H _).mp w.2))⟩
    change MonoidAlgebra.single (Sum.inr ⟨(g • w).1, _⟩) 1 = MonoidAlgebra.single (Sum.inr (g • u)) 1; congr 2; exact Subtype.ext ((val_smul_primesAbove F H U g w).trans (val_smul_primesAbove F H V g u).symm)

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private def plProj (U V : Finset (HeightOneSpectrum (𝓞 F))) : placeLatticeModule F H ∅ V →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ U := by
  classical
  exact plMap F H (Sum.elim (fun ⟨_, hw⟩ ↦ False.elim (by simp [infPlacesAbove] at hw)) (fun w ↦ if h : w.1.under (𝓞 F) ∈ U then MonoidAlgebra.single (Sum.inr ⟨w.1, (mem_pa_iff F H _).mpr h⟩) 1 else 0)) fun g p ↦ by
    rcases p with ⟨_, hw⟩ | w; { simp [infPlacesAbove] at hw }; have hu : (g • w).1.under (𝓞 F) ∈ U ↔ w.1.under (𝓞 F) ∈ U := by rw [under_smul_pa F H g w]
    change (if h₀ : (g • w).1.under (𝓞 F) ∈ U then _ else _) = (Representation.ofMulAction ℤ _ _ g) (if h₀ : w.1.under (𝓞 F) ∈ U then _ else _)
    by_cases h : w.1.under (𝓞 F) ∈ U; { simp only [hu.mpr h, h, ↓reduceDIte, Representation.ofMulAction_single]; let u : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) ↑U) := ⟨w.1, (mem_pa_iff F H _).mpr h⟩; change MonoidAlgebra.single (Sum.inr ⟨(g • w).1, _⟩) 1 = MonoidAlgebra.single (Sum.inr (g • u)) 1; congr 2; exact Subtype.ext ((val_smul_primesAbove F H V g w).trans (val_smul_primesAbove F H U g u).symm) }; { simp only [mt hu.mp h, h, ↓reduceDIte, map_zero] }

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma pl_split_sum {S₁ S₂ S : Finset (HeightOneSpectrum (𝓞 F))} (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) (hdisj : Disjoint S₁ S₂) (hun : ∀ v, v ∈ S ↔ v ∈ S₁ ∨ v ∈ S₂) :
    (plIncl F H h₁).comp (plProj F H S₁ S) + (plIncl F H h₂).comp (plProj F H S₂ S) = LinearMap.id := by
  classical
  let e := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S)).asModuleEquiv; ext x; rw [← e.symm_apply_apply x]
  induction e x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ h₁' h₂' => simp only [map_add, h₁', h₂']
  | single p k => have hs : e.symm (MonoidAlgebra.single p k) = k • e.symm (MonoidAlgebra.single p 1) := (by apply e.injective; simp [MonoidAlgebra.smul_single]); rw [hs, map_zsmul, map_zsmul]; congr 1; rcases p with ⟨_, hw⟩ | w; { simp [infPlacesAbove] at hw }; rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, plProj, plProj, plMap_single, plMap_single, Sum.elim_inr, Sum.elim_inr]; rcases (hun _).mp ((mem_pa_iff F H _).mp w.2) with ha | hb; { simp only [ha, Finset.disjoint_left.mp hdisj ha, ↓reduceDIte, map_zero, add_zero, plIncl, plMap_single, Sum.elim_inr]; rfl }; { simp only [Finset.disjoint_right.mp hdisj hb, hb, ↓reduceDIte, map_zero, zero_add, plIncl, plMap_single, Sum.elim_inr]; rfl }

private lemma selmerToRayDualT_comp_depletion {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S) (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    (selmerToRayDualT F H S₀ T hT_cond1).comp (selmerDepletionMap F H hS T) = selmerToRayDualT F H S T hT_cond1 := by
  ext x; obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective ((selmerRep F H S T).asModuleEquiv x); change selmerToRayDualAddT F H S₀ T hT_cond1 (QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionals F H S₀ T) (AddMonoidHom.id _) (divisorFunctionals_anti_left F H hS T) ((selmerRep F H S T).asModuleEquiv x)) = selmerToRayDualAddT F H S T hT_cond1 ((selmerRep F H S T).asModuleEquiv x); rw [← hφ]; rfl

/-- Depleting from `Sram` to `Sig_ℓ = sigmaEll F H Sram G'` is an isomorphism on the faithful
`χ`-component `R = O[G]_χ` (`bs-refs/dk.txt` L1870–1884). -/
theorem selmerDepletion_sigmaEll_chiComponent_bijective
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    let hsub : sigmaEll F H Sram G' ⊆ Sram := by
      classical exact Finset.filter_subset _ _
    Function.Bijective ((selmerDepletionMap F H hsub D.T).baseChange R) := by
  classical
  let G := H ≃ₐ[F] H; let Sig_ℓ := sigmaEll F H Sram G'; have hsub : Sig_ℓ ⊆ Sram := Finset.filter_subset _ _; let R := chiComponent O G G' χ; let R₀ := minusGroupRing O G (cmConjAut F H); let hcG' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index; let _ : Algebra R₀ R := (minusGroupRingToChi hcG' χ hχ_odd).toRingHom.toAlgebra; have _ : IsScalarTower (MonoidAlgebra ℤ G) R₀ R := algebra_minusGroupRing_chiComponent F H O D.hℓ_odd G' hG'_index χ hχ_odd; have _ : Module.Flat ℤ O := moduleFlat_int_of_isDVR_padicInt ℓ O; have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O; have hST : Disjoint Sram D.T := disjoint_sram_T F H D Sram hSram; let Diff := Sram \ Sig_ℓ; let π₀ := selmerDepletionMap F H hsub D.T; let ι₀ := (placeLatticeToSelmer F H Sram D.T).comp (plIncl F H (Finset.sdiff_subset (s := Sram) (t := Sig_ℓ)))
  have hπD : π₀.comp ι₀ = 0 := by
    let e := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ Diff)).asModuleEquiv; ext x; rw [← e.symm_apply_apply x]; induction e x using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single p k => have hs : e.symm (MonoidAlgebra.single p k) = k • e.symm (MonoidAlgebra.single p 1) := (by apply e.injective; simp [MonoidAlgebra.smul_single]); rw [hs, map_zsmul, map_zsmul]; congr 1; rcases p with ⟨_, hw⟩ | w; { simp [infPlacesAbove] at hw }; rw [LinearMap.comp_apply, LinearMap.comp_apply, plIncl, plMap_single, Sum.elim_inr, LinearMap.zero_apply]; apply (selmerRep F H Sig_ℓ D.T).asModuleEquiv.injective; rw [map_zero]; simp only [π₀, selmerDepletionMap, placeLatticeToSelmer, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]; change QuotientAddGroup.map _ _ (AddMonoidHom.id _) _ (Finsupp.linearCombination ℤ _ (Finsupp.single (Sum.inr _) 1)) = 0; rw [Finsupp.linearCombination_single, one_zsmul]; change (QuotientAddGroup.mk _ : SelmerCarrier F H Sig_ℓ D.T) = 0; rw [QuotientAddGroup.eq_zero_iff]; refine ⟨Pi.single w.1 1, fun q hq ↦ Pi.single_eq_of_ne' (fun heq ↦ ?_) 1, rfl⟩; subst heq; have hwDiff := (mem_pa_iff F H _).mp w.2; rcases hq with hq | ⟨v', hv', hlo'⟩; { exact not_mem_support_of_disjoint F H hST (Finset.sdiff_subset hwDiff) hq }; { exact (Finset.mem_sdiff.mp hwDiff).2 ((HeightOneSpectrum.ext (show (w.1.under (𝓞 F)).asIdeal = v'.asIdeal from hlo'.over.symm)) ▸ hv') }
  have hπS₀ : π₀.comp ((placeLatticeToSelmer F H Sram D.T).comp (plIncl F H hsub)) = placeLatticeToSelmer F H Sig_ℓ D.T := by
    let e := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ Sig_ℓ)).asModuleEquiv; ext x; rw [← e.symm_apply_apply x]; induction e x using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single p k => have hs : e.symm (MonoidAlgebra.single p k) = k • e.symm (MonoidAlgebra.single p 1) := (by apply e.injective; simp [MonoidAlgebra.smul_single]); rw [hs, map_zsmul, map_zsmul]; congr 1; rcases p with ⟨_, hw⟩ | w; { simp [infPlacesAbove] at hw }; rw [LinearMap.comp_apply, LinearMap.comp_apply, plIncl, plMap_single, Sum.elim_inr]; apply (selmerRep F H Sig_ℓ D.T).asModuleEquiv.injective; simp only [π₀, selmerDepletionMap, placeLatticeToSelmer, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]; erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]; rfl
  have hex_R₀ : Function.Exact (ι₀.baseChange R₀) (π₀.baseChange R₀) := fun x ↦ ⟨fun hx ↦ by
    have hx' : (selmerToRayDualT F H Sram D.T D.hT_cond1).baseChange R₀ x = 0 := (by rw [← selmerToRayDualT_comp_depletion F H hsub D.hT_cond1, LinearMap.baseChange_comp, LinearMap.comp_apply, hx, map_zero]); obtain ⟨y, rfl⟩ := (exact_placeLatticeToSelmer_selmerToRayDualT F H Sram D.T hST D.hT_cond1 O h2O x).mp hx'; have hsum := pl_split_sum F H (Finset.sdiff_subset (s := Sram) (t := Sig_ℓ)) hsub Finset.sdiff_disjoint (fun v ↦ by rw [← Finset.mem_union, Finset.sdiff_union_of_subset hsub]); have hs := congrArg (fun f : _ →ₗ[R₀] _ ↦ f y) (by rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add, hsum, LinearMap.baseChange_id] : (plIncl F H (Finset.sdiff_subset (s := Sram) (t := Sig_ℓ))).baseChange R₀ ∘ₗ (plProj F H Diff Sram).baseChange R₀ + (plIncl F H hsub).baseChange R₀ ∘ₗ (plProj F H Sig_ℓ Sram).baseChange R₀ = LinearMap.id); simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hs; have hy0 : (placeLatticeToSelmer F H Sig_ℓ D.T).baseChange R₀ ((plProj F H Sig_ℓ Sram).baseChange R₀ y) = 0 := (by rw [← hπS₀, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply]; nth_rw 1 [← hs] at hx; rw [map_add, map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.comp_assoc, show π₀ ∘ₗ ι₀ = 0 from hπD, LinearMap.baseChange_zero, LinearMap.zero_apply, zero_add] at hx; exact hx); have hp0 := (placeLatticeToSelmer_baseChange_injective F H Sig_ℓ D.T (Finset.disjoint_of_subset_left hsub hST) D.hT_cond1 O h2O) (hy0.trans (map_zero _).symm); refine ⟨(plProj F H Diff Sram).baseChange R₀ y, ?_⟩; rw [LinearMap.baseChange_comp, LinearMap.comp_apply]; conv_rhs => rw [← hs, hp0, map_zero, add_zero],
    fun ⟨y, hy⟩ ↦ by rw [← hy, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπD, LinearMap.baseChange_zero, LinearMap.zero_apply]⟩
  have hex_R : Function.Exact (ι₀.baseChange R) (π₀.baseChange R) := fun x ↦ by
    have hsurj_R₀ := LinearMap.lTensor_surjective R₀ (selmerDepletionMap_surjective F H hsub D.T); have hcancel : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) M] [Module (MonoidAlgebra ℤ G) N] (f : M →ₗ[MonoidAlgebra ℤ G] N) (t : R ⊗[R₀] (R₀ ⊗[MonoidAlgebra ℤ G] M)), TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R N (((f.baseChange R₀).lTensor R) t) = f.baseChange R (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R M t) := fun f t ↦ by
      induction t using TensorProduct.inductionOn with | tmul _ u => { induction u using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂] } | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    let eD := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R (placeLatticeModule F H ∅ Diff); let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R (SelmerModule F H Sram D.T); let eS₀ := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R (SelmerModule F H Sig_ℓ D.T); rw [show π₀.baseChange R x = 0 ↔ (π₀.baseChange R₀).lTensor R (eS.symm x) = 0 by rw [← eS₀.map_eq_zero_iff, hcancel π₀, eS.apply_symm_apply], lTensor_exact R hex_R₀ hsurj_R₀ (eS.symm x)]; exact ⟨fun ⟨y, hy⟩ ↦ ⟨eD y, by rw [← hcancel ι₀, hy, eS.apply_symm_apply]⟩, fun ⟨y, hy⟩ ↦ ⟨eD.symm y, eS.injective (by rw [hcancel ι₀, eD.apply_symm_apply, hy, eS.apply_symm_apply])⟩⟩
  have _ : Subsingleton (R ⊗[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ Diff) := placeLattice_chiComponent_subsingleton F H Sram Diff Finset.sdiff_subset G' Finset.sdiff_disjoint O hG'_coprime χ hχ_faithful; refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, LinearMap.lTensor_surjective R (selmerDepletionMap_surjective F H hsub D.T)⟩; obtain ⟨y, rfl⟩ := (hex_R x).mp hx; rw [Subsingleton.elim y 0, map_zero]

omit [Field F] [NumberField F] [IsTotallyReal F] [Field H] [NumberField H] [IsCMField H] [Algebra F H] [IsAbelianGalois F H] in
private lemma baer_int_addCircle : Module.Baer ℤ (AddCircle (1 : ℚ)) := by
  intro I g; let k := Submodule.IsPrincipal.generator I; have hk : I = Ideal.span {k} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  by_cases hk0 : k = 0; { refine ⟨0, fun x hx ↦ ?_⟩; have hx0 : x = 0 := (by rw [hk, hk0, Ideal.span_singleton_zero, Submodule.mem_bot] at hx; exact hx); subst hx0; exact (map_zero g).symm }
  { refine ⟨LinearMap.toSpanSingleton ℤ (AddCircle (1 : ℚ)) (DivisibleBy.div (g ⟨k, Submodule.IsPrincipal.generator_mem I⟩) k), fun x hx ↦ ?_⟩; have hx' := hx; rw [hk, Ideal.mem_span_singleton] at hx'; obtain ⟨a, rfl⟩ := hx'; have h1 : (⟨k * a, hx⟩ : I) = a • ⟨k, Submodule.IsPrincipal.generator_mem I⟩ := Subtype.ext (by simp [mul_comm]); change (k * a) • DivisibleBy.div (g ⟨k, Submodule.IsPrincipal.generator_mem I⟩) k = g ⟨k * a, hx⟩; rw [h1, map_zsmul, mul_comm k a, mul_smul, DivisibleBy.div_cancel _ hk0] }

omit [IsTotallyReal F] [IsCMField H] in
private lemma ramificationIdx_fixedField_eq_card (I : Subgroup (H ≃ₐ[F] H)) (p : HeightOneSpectrum (𝓞 H)) (hpI : I ≤ p.asIdeal.inertia (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _; (p.under (𝓞 (IntermediateField.fixedField I))).asIdeal.ramificationIdx' p.asIdeal = Nat.card I := by
  let K := IntermediateField.fixedField I; let _ : NumberField K := NumberField.of_intermediateField K; let _ : IsGalois K H := IsGalois.tower_top_of_isGalois F K H; have _ : Algebra.IsIntegral (𝓞 K) (𝓞 H) := Algebra.IsIntegral.tower_top ℤ; have _ : IsGaloisGroup (H ≃ₐ[K] H) (𝓞 K) (𝓞 H) := IsGaloisGroup.of_isFractionRing (H ≃ₐ[K] H) (𝓞 K) (𝓞 H) K H
  have _ : p.asIdeal.LiesOver (p.under (𝓞 K)).asIdeal := ⟨rfl⟩; have _ : Finite (𝓞 K ⧸ (p.under (𝓞 K)).asIdeal) := Ring.HasFiniteQuotients.finiteQuotient (p.under (𝓞 K)).ne_bot; have _ : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 H) (p.under (𝓞 K)).asIdeal := inferInstance
  have htop : p.asIdeal.inertia (H ≃ₐ[K] H) = ⊤ := eq_top_iff.mpr fun σ _ ↦ Ideal.mem_inertia.mpr fun a ↦ (show σ • a = (galFixedFieldEquiv I σ : H ≃ₐ[F] H) • a from RingOfIntegers.ext rfl) ▸ Ideal.mem_inertia.mp (hpI (galFixedFieldEquiv I σ).2) a
  have hcard : Nat.card (p.asIdeal.inertia (H ≃ₐ[K] H)) = Nat.card I := by rw [htop, Subgroup.card_top, Nat.card_congr (galFixedFieldEquiv I).toEquiv]
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (p.under (𝓞 K)).asIdeal p.asIdeal (p.under (𝓞 K)).ne_bot, ← Ideal.ramificationIdxIn_eq_ramificationIdx (p.under (𝓞 K)).asIdeal p.asIdeal (H ≃ₐ[K] H), ← Ideal.card_inertia_eq_ramificationIdxIn (G := H ≃ₐ[K] H) (p.under (𝓞 K)).asIdeal p.asIdeal, hcard]

/-- Integral core of DK Lemma 5.5 (Claim (70) & eq. (71), `bs-refs/dk.txt` L1900–1969):
for every prime `w` of `H` lying over `Sig_ℓ = sigmaEll F H Sram G'`, the image of
`[w] - [c • w]` under `placeLatticeToSelmer` lies in `N_I • Sel_{Sig_ℓ}^T(H)`. -/
theorem placeLattice_sub_conj_mem_norm_smul_selmer
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (I : Subgroup (H ≃ₐ[F] H)) (hI_ne : I ≠ ⊥) (hI_ell : IsPGroup ℓ I)
    (hI_inertia : ∀ v ∈ sigmaEll F H Sram G', ∀ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H))
    (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
      (sigmaEll F H Sram G' : Set (HeightOneSpectrum (𝓞 F))))) :
    let Sig_ℓ := sigmaEll F H Sram G'
    let eY := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ Sig_ℓ)).asModuleEquiv
    letI : Fintype I := Fintype.ofFinite I
    let N_I : MonoidAlgebra ℤ (H ≃ₐ[F] H) := TauCeti.subgroupCharSum (1 : (H ≃ₐ[F] H) →* ℤ) I
    ∃ x : SelmerModule F H Sig_ℓ D.T,
      placeLatticeToSelmer F H Sig_ℓ D.T
        (eY.symm (MonoidAlgebra.single (Sum.inr w) 1 -
          MonoidAlgebra.single (Sum.inr (cmConjAut F H • w)) 1)) = N_I • x := by
  classical
  let _ := hG'_coprime; let _ := hI_ne; let _ := hI_ell; let G := H ≃ₐ[F] H; let c := cmConjAut F H; let Sig_ℓ := sigmaEll F H Sram G'; let 𝔪 := smoothingModulusT F H D.T; let eY := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ Sig_ℓ)).asModuleEquiv; let e := Nat.card I; let _ : Fintype I := Fintype.ofFinite I; have he_q : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcG' : c ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index; have hc_ne : c ≠ 1 := cmConjAut_ne_one F H; have hc_sq : c * c = 1 := cmConjAut_mul_self F H; have hST : Disjoint Sig_ℓ D.T := Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (disjoint_sram_T F H D Sram hSram)
  let W := {p : HeightOneSpectrum (𝓞 H) // p ∉ 𝔪.support}; let gW (σ : G) : W ≃ W := ⟨fun p ↦ ⟨actPlace σ p.1, fun hm ↦ p.2 ((actPlace_mem_support_iff D.T σ p.1).mp hm)⟩, fun p ↦ ⟨actPlace σ⁻¹ p.1, fun hm ↦ p.2 ((actPlace_mem_support_iff D.T σ⁻¹ p.1).mp hm)⟩, fun p ↦ Subtype.ext (by simp [← actPlace_mul]), fun p ↦ Subtype.ext (by simp [← actPlace_mul])⟩
  let gAct (σ : G) : (W →₀ ℤ) →+ (W →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (gW σ); have hgAct_single (σ : G) (p : W) (k : ℤ) : gAct σ (Finsupp.single p k) = Finsupp.single (gW σ p) k := Finsupp.mapDomain_single
  have hgAct_apply (σ : G) (a : W →₀ ℤ) (p : W) : gAct σ a p = a (gW σ⁻¹ p) := by have hinv : gW σ (gW σ⁻¹ p) = p := Subtype.ext (by simp [gW, ← actPlace_mul]); change (Finsupp.mapDomain (gW σ) a) p = a (gW σ⁻¹ p); conv_lhs => rw [← hinv]; exact Finsupp.mapDomain_apply_of_injective (gW σ).injective a (gW σ⁻¹ p)
  have hgAct_mul (σ τ : G) (a : W →₀ ℤ) : gAct (σ * τ) a = gAct σ (gAct τ a) := by ext p; rw [hgAct_apply, hgAct_apply, hgAct_apply]; congr 1
  let nI : (W →₀ ℤ) →+ (W →₀ ℤ) := ⟨⟨fun a ↦ ∑ σ : I, gAct σ.1 a, by simp⟩, fun _ _ ↦ by simp only [map_add, Finset.sum_add_distrib]⟩
  let divMap : Additive (smoothUnits F H D.T) →+ (W →₀ ℤ) := ⟨⟨fun u ↦ Finsupp.onFinset ((hasFiniteSupport_placeOrd (Additive.toMul u).1).toFinset.subtype _) (fun p ↦ placeOrd p.1 (Additive.toMul u).1) fun _ hp ↦ Finset.mem_subtype.mpr ((hasFiniteSupport_placeOrd (Additive.toMul u).1).mem_toFinset.mpr hp), Finsupp.ext fun _ ↦ by simp [placeOrd_one]⟩, fun u v ↦ Finsupp.ext fun p ↦ by change placeOrd p.1 ((Additive.toMul u).1 * (Additive.toMul v).1) = _; rw [placeOrd_mul]; rfl⟩
  have hd_add (a b : smoothUnits F H D.T) : divMap (Additive.ofMul (a * b)) = divMap (Additive.ofMul a) + divMap (Additive.ofMul b) := divMap.map_add (Additive.ofMul a) (Additive.ofMul b); have hd_neg (a : smoothUnits F H D.T) : divMap (Additive.ofMul a⁻¹) = -divMap (Additive.ofMul a) := divMap.map_neg (Additive.ofMul a)
  have hdiv_gAct (σ : G) (u : smoothUnits F H D.T) : gAct σ (divMap (Additive.ofMul u)) = divMap (Additive.ofMul (mapSmoothUnit D.T σ u)) := by ext p; rw [hgAct_apply]; change placeOrd (actPlace σ⁻¹ p.1) u.1 = placeOrd p.1 (Units.map σ.toMonoidHom u.1); exact (placeOrd_actPlace σ (actPlace σ⁻¹ p.1) u.1).symm.trans (by rw [← actPlace_mul, mul_inv_cancel, actPlace_one])
  let L : AddSubgroup (W →₀ ℤ) := divMap.range ⊔ nI.range ⊔ AddSubgroup.closure {d | ∃ a : W →₀ ℤ, d = a + gAct c a}
  have hsubConj_L : ∀ z ∈ L, ∃ (u : smoothUnits F H D.T) (b : W →₀ ℤ), z - gAct c z = divMap (Additive.ofMul (u * (mapSmoothUnit D.T c u)⁻¹)) + nI b := by
    let S : AddSubgroup (W →₀ ℤ) :=
      { carrier := {z | ∃ (u : smoothUnits F H D.T) (b : W →₀ ℤ), z - gAct c z = divMap (Additive.ofMul (u * (mapSmoothUnit D.T c u)⁻¹)) + nI b}, zero_mem' := ⟨1, 0, by simp⟩
        add_mem' := by rintro x y ⟨u₁, b₁, h₁⟩ ⟨u₂, b₂, h₂⟩; exact ⟨u₁ * u₂, b₁ + b₂, by rw [show u₁ * u₂ * (mapSmoothUnit D.T c (u₁ * u₂))⁻¹ = (u₁ * (mapSmoothUnit D.T c u₁)⁻¹) * (u₂ * (mapSmoothUnit D.T c u₂)⁻¹) by rw [map_mul, mul_inv, mul_mul_mul_comm], hd_add, map_add, map_add, add_sub_add_comm, h₁, h₂]; abel⟩
        neg_mem' := by rintro x ⟨u, b, hx⟩; exact ⟨u⁻¹, -b, by rw [show u⁻¹ * (mapSmoothUnit D.T c u⁻¹)⁻¹ = (u * (mapSmoothUnit D.T c u)⁻¹)⁻¹ by rw [map_inv, mul_inv, inv_inv, mul_comm u⁻¹ _], hd_neg, show -x - gAct c (-x) = -(x - gAct c x) by rw [map_neg]; abel, hx, neg_add, map_neg]⟩ }
    have hLS : L ≤ S := sup_le (sup_le (by rintro _ ⟨u, rfl⟩; refine ⟨Additive.toMul u, 0, ?_⟩; change divMap (Additive.ofMul (Additive.toMul u)) - gAct c (divMap (Additive.ofMul (Additive.toMul u))) = _; rw [hdiv_gAct, map_zero, add_zero, hd_add, hd_neg, sub_eq_add_neg]) (by rintro _ ⟨b, rfl⟩; refine ⟨1, b - gAct c b, ?_⟩; simp only [mul_one, map_one, inv_one, show Additive.ofMul (1 : smoothUnits F H D.T) = 0 from rfl, map_zero, zero_add]; change nI b - gAct c (nI b) = nI (b - gAct c b); rw [map_sub]; congr 1; change gAct c (∑ σ : I, gAct σ.1 b) = ∑ σ : I, gAct σ.1 (gAct c b); rw [map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← hgAct_mul, ← hgAct_mul, mul_comm c σ.1])) ((AddSubgroup.closure_le _).mpr <| by rintro _ ⟨a, rfl⟩; exact ⟨1, 0, by simp only [mul_one, map_one, inv_one, show Additive.ofMul (1 : smoothUnits F H D.T) = 0 from rfl, map_zero, add_zero, map_add]; rw [show gAct c (gAct c a) = a by rw [← hgAct_mul, hc_sq]; ext p; simp [hgAct_apply, gW, actPlace_one]]; abel⟩)
    exact fun z hz ↦ hLS hz
  have hSig_not_T : ∀ p : HeightOneSpectrum (𝓞 H), p.under (𝓞 F) ∈ Sig_ℓ → p ∉ 𝔪.support := fun p hp ↦ not_mem_support_of_disjoint F H hST hp; have hSig_c_ne : ∀ p : HeightOneSpectrum (𝓞 H), p.under (𝓞 F) ∈ Sig_ℓ → actPlace c p ≠ p := fun p hp heq ↦ hc_ne (Subgroup.mem_bot.mp <| ((Finset.mem_filter.mp hp).2 p ⟨rfl⟩) ▸ (⟨heq, hcG'⟩ : c ∈ decompSubgroup F H p ⊓ G')); have hSig_inertia : ∀ p : HeightOneSpectrum (𝓞 H), p.under (𝓞 F) ∈ Sig_ℓ → I ≤ p.asIdeal.inertia G := fun p hp ↦ hI_inertia (p.under (𝓞 F)) hp p ⟨rfl⟩; have hSig_fix : ∀ p : HeightOneSpectrum (𝓞 H), p.under (𝓞 F) ∈ Sig_ℓ → ∀ σ ∈ I, actPlace σ p = p := fun p hp σ hσ ↦ HeightOneSpectrum.ext (by rw [asIdeal_actPlace]; exact Ideal.inertia_le_stabilizer p.asIdeal (hSig_inertia p hp hσ))
  let Jset : Type := {p : W // p.1 ∈ primesAboveFinset F H Sig_ℓ}; have _ : Finite Jset := Finite.of_injective (fun p : Jset ↦ (⟨p.1.1, p.2⟩ : ↥(primesAboveFinset F H Sig_ℓ))) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl
  have hJ_mem (p : W) : p.1 ∈ primesAboveFinset F H Sig_ℓ ↔ p.1.under (𝓞 F) ∈ Sig_ℓ := by rw [mem_primesAboveFinset_iff]; exact ⟨fun ⟨v, hv, hlo⟩ ↦ (HeightOneSpectrum.ext hlo.over.symm : p.1.under (𝓞 F) = v) ▸ hv, fun h ↦ ⟨_, h, ⟨rfl⟩⟩⟩
  let wSig : w.1.under (𝓞 F) ∈ Sig_ℓ := (mem_pa_iff F H w.1).mp w.2; let w₀ : Jset := ⟨⟨w.1, hSig_not_T w.1 wSig⟩, (hJ_mem _).mpr wSig⟩; let gJ (p : Jset) : Jset := ⟨gW c p.1, (hJ_mem _).mpr <| by have hp := (hJ_mem p.1).mp p.2; have hc_u := under_smul_pa F H c ⟨p.1.1, (mem_pa_iff F H _).mpr hp⟩; rw [val_smul_primesAbove] at hc_u; exact hc_u.symm ▸ hp⟩
  let S_r : Setoid Jset := ⟨fun p q ↦ p = q ∨ p = gJ q, fun p ↦ Or.inl rfl, fun {p q} h ↦ by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Subtype.ext (Subtype.ext (by change _ = actPlace c (actPlace c _); rw [← actPlace_mul, hc_sq, actPlace_one]))), fun {p q r} h₁ h₂ ↦ by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl; exact Or.inl (Subtype.ext (Subtype.ext (by change actPlace c (actPlace c _) = _; rw [← actPlace_mul, hc_sq, actPlace_one])))⟩
  let Q := Quotient S_r; let _ : Fintype Q := Fintype.ofFinite Q; let rep (q : Q) : Jset := if hq : q = Quotient.mk S_r w₀ then w₀ else Quot.out q; have hrep_mk (q : Q) : Quotient.mk S_r (rep q) = q := by dsimp only [rep]; split_ifs with hq; exact hq.symm; exact Quotient.out_eq q
  have hrep_w₀ : rep (Quotient.mk S_r w₀) = w₀ := by dsimp [rep]; split_ifs with h; rfl; exact absurd rfl h
  have hrep_ne_c : ∀ q₁ q₂ : Q, rep q₁ ≠ gJ (rep q₂) := fun q₁ q₂ heq ↦ by have hmk : Quotient.mk S_r (rep q₁) = Quotient.mk S_r (gJ (rep q₂)) := congrArg (Quotient.mk S_r) heq; have hq2 : Quotient.mk S_r (gJ (rep q₂)) = q₂ := (@Quotient.sound Jset S_r (gJ (rep q₂)) (rep q₂) (Or.inr rfl)).trans (hrep_mk q₂); rw [hrep_mk, hq2] at hmk; subst hmk; exact hSig_c_ne (rep q₁).1.1 ((hJ_mem _).mp (rep q₁).2) (congrArg (fun p : Jset ↦ p.1.1) heq.symm)
  have hrep_inj : Function.Injective rep := fun q₁ q₂ h ↦ by rw [← hrep_mk q₁, ← hrep_mk q₂, h]
  have hclaim70 : ∀ a : Q → ℤ, (∑ q : Q, a q • QuotientAddGroup.mk (Finsupp.single (rep q).1 1 : W →₀ ℤ) : (W →₀ ℤ) ⧸ L) = 0 → ∀ q : Q, (e : ℤ) ∣ a q := fun a ha q ↦ by
    let z : W →₀ ℤ := ∑ q' : Q, a q' • Finsupp.single (rep q').1 1; have hzL : z ∈ L := by rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sum]; exact ha ▸ Finset.sum_congr rfl fun q' _ ↦ (QuotientAddGroup.mk' L).map_zsmul _ _
    obtain ⟨u, b, hzx⟩ := hsubConj_L z hzL; let x : smoothUnits F H D.T := u * (mapSmoothUnit D.T c u)⁻¹; have hdiv_eq : divMap (Additive.ofMul x) = z - gAct c z - nI b := eq_sub_of_add_eq hzx.symm
    have hfix : ∀ σ ∈ I, mapSmoothUnit D.T σ x = x := fun σ hσ ↦ by
      have hdiv_fix : gAct σ (divMap (Additive.ofMul x)) = divMap (Additive.ofMul x) := by
        rw [hdiv_eq, map_sub, map_sub]; have hz_fix : gAct σ z = z := (by simp only [z, map_sum, map_zsmul, hgAct_single]; exact Finset.sum_congr rfl fun q' _ ↦ congrArg (fun p ↦ a q' • Finsupp.single p 1) (Subtype.ext (hSig_fix _ ((hJ_mem _).mp (rep q').2) σ hσ))); have hcz_fix : gAct σ (gAct c z) = gAct c z := (by rw [← hgAct_mul, mul_comm σ c, hgAct_mul, hz_fix]); have hnI_fix : gAct σ (nI b) = nI b := (by change gAct σ (∑ τ : I, gAct τ.1 b) = ∑ τ : I, gAct τ.1 b; rw [map_sum]; refine Fintype.sum_equiv (Equiv.mulLeft ⟨σ, hσ⟩) _ _ fun τ ↦ ?_; rw [← hgAct_mul]; rfl); rw [hz_fix, hcz_fix, hnI_fix]
      have h0 : ∀ p : HeightOneSpectrum (𝓞 H), placeOrd p (mapSmoothUnit D.T σ x * x⁻¹).1 = 0 := fun p ↦ by by_cases hp : p ∈ 𝔪.support; { have hv1 : p.valuation H ((mapSmoothUnit D.T σ x * x⁻¹).1 : H) = 1 := Ideal.valuation_eq_one_of_mem_congruenceSubgroup (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp (mem_congruenceSubgroup.mp (mapSmoothUnit D.T σ x * x⁻¹).2)).1 ((Modulus.mem_support_iff 𝔪 p).mp hp); rw [placeOrd, hv1, WithZero.log_one, neg_zero] }; { have hv : divMap (Additive.ofMul (mapSmoothUnit D.T σ x * x⁻¹)) = 0 := (by rw [hd_add, hd_neg, ← hdiv_gAct, hdiv_fix, add_neg_cancel]); exact congrArg (fun f : W →₀ ℤ ↦ f ⟨p, hp⟩) hv }
      have hprin : toPrincipalIdeal (𝓞 H) H (mapSmoothUnit D.T σ x * x⁻¹).1 = 1 := FractionalIdeal.units_ext_count fun p ↦ by rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, Units.val_one, FractionalIdeal.count_one]; exact h0 p
      obtain ⟨η, hη⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hprin; have hη_eq : Units.map (algebraMap (𝓞 H) H).toMonoidHom η = (mapSmoothUnit D.T σ x * x⁻¹).1 := Units.ext (congrArg (fun t : Hˣ ↦ (t : H)) hη); have hη_sm : η ∈ smoothUnitsT F H D.T := by rw [smoothUnitsT, mem_unitsCongruenceSubgroup]; convert mem_congruenceSubgroup.mp (mapSmoothUnit D.T σ x * x⁻¹).2
      have hη_real : NumberField.IsCMField.unitsComplexConj H η = η := (NumberField.IsCMField.unitsComplexConj_eq_self_iff H η).mpr (smoothUnitsT_le_realUnits F H D.T D.hT_cond1 hη_sm); have hcc_u : mapSmoothUnit D.T c (mapSmoothUnit D.T c u) = u := Subtype.ext (Units.ext (AlgEquiv.congr_fun hc_sq (u.1 : H))); have hcx : mapSmoothUnit D.T c x = x⁻¹ := by simp only [x, map_mul, map_inv, hcc_u, mul_inv_rev, inv_inv, mul_comm]
      have hcs : mapSmoothUnit D.T c (mapSmoothUnit D.T σ x) = mapSmoothUnit D.T σ (mapSmoothUnit D.T c x) := Subtype.ext (Units.ext (AlgEquiv.congr_fun (mul_comm c σ) (x.1 : H)))
      have hcm_comm : mapSmoothUnit D.T c (mapSmoothUnit D.T σ x * x⁻¹) = (mapSmoothUnit D.T σ x * x⁻¹)⁻¹ := (by rw [map_mul, map_inv, hcs, hcx, map_inv, inv_inv] : mapSmoothUnit D.T c (mapSmoothUnit D.T σ x * x⁻¹) = (mapSmoothUnit D.T σ x)⁻¹ * x).trans (by rw [mul_inv_rev, inv_inv, mul_comm])
      have hη_inv : NumberField.IsCMField.unitsComplexConj H η = η⁻¹ := Units.ext <| NumberField.RingOfIntegers.ext <| by change c ((Units.map (algebraMap (𝓞 H) H).toMonoidHom η).1 : H) = ((Units.map (algebraMap (𝓞 H) H).toMonoidHom η⁻¹).1 : H); rw [map_inv, hη_eq]; exact congrArg (fun t : smoothUnits F H D.T ↦ (t.1 : H)) hcm_comm
      have hη1 : η = 1 := by rw [← Subgroup.mem_bot, ← smoothUnitsT_inf_torsion_eq_bot F H D.T D.hT_cond1]; exact ⟨hη_sm, (CommGroup.mem_torsion η).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by rw [sq]; nth_rw 2 [← hη_real]; rw [hη_inv, mul_inv_cancel]⟩)⟩
      exact mul_inv_eq_one.mp (Subtype.ext (Units.ext (by have hη0 := congrArg (fun t : Hˣ ↦ (t : H)) hη; rw [hη1, map_one, Units.val_one] at hη0; exact hη0.symm)))
    let K := IntermediateField.fixedField I; let _ : NumberField K := NumberField.of_intermediateField K; have hxK : (x.1 : H) ∈ K := (by rw [IntermediateField.mem_fixedField_iff]; intro σ hσ; exact congrArg (fun t : smoothUnits F H D.T ↦ (t.1 : H)) (hfix σ hσ)); let x₀ : Kˣ := ⟨⟨x.1, hxK⟩, ⟨x.1⁻¹, K.inv_mem hxK⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
    have hram : (e : ℤ) ∣ placeOrd (rep q).1.1 x.1 := by rw [← (Units.ext rfl : Units.map (algebraMap K H).toMonoidHom x₀ = x.1), placeOrd_algebraMap K H (rep q).1.1 x₀, ramificationIdx_fixedField_eq_card F H I (rep q).1.1 (hSig_inertia _ ((hJ_mem _).mp (rep q).2))]; exact dvd_mul_right _ _
    have heval : placeOrd (rep q).1.1 x.1 = a q - (e : ℤ) * b (rep q).1 := by change divMap (Additive.ofMul x) (rep q).1 = _; rw [hdiv_eq, Finsupp.coe_sub, Finsupp.coe_sub, Pi.sub_apply, Pi.sub_apply]; have hz_q : z (rep q).1 = a q := (by rw [Finset.sum_apply', Finset.sum_eq_single q (fun q' _ hne ↦ by simp [Finsupp.smul_single, Subtype.val_injective.ne (hrep_inj.ne hne)]) (fun h ↦ absurd (Finset.mem_univ q) h)]; simp); have hcz_q : gAct c z (rep q).1 = 0 := (by simp only [z, map_sum, map_zsmul, hgAct_single]; rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun q' _ ↦ by simp [Finsupp.smul_single, show gW c (rep q').1 ≠ (rep q).1 from fun h ↦ hrep_ne_c q q' (Subtype.ext h.symm)]); have hnI_q : nI b (rep q).1 = (e : ℤ) * b (rep q).1 := (by change (∑ σ : I, gAct σ.1 b) (rep q).1 = _; rw [Finset.sum_apply']; have hterm : ∀ σ : I, gAct σ.1 b (rep q).1 = b (rep q).1 := fun σ ↦ (by rw [hgAct_apply]; exact congrArg b (Subtype.ext (hSig_fix _ ((hJ_mem _).mp (rep q).2) σ⁻¹ (I.inv_mem σ.2)))); simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]; rfl); rw [hz_q, hcz_q, hnI_q, sub_zero]
    rw [heval] at hram; obtain ⟨m, hm⟩ := hram; exact ⟨m + b (rep q).1, by linarith⟩
  let gQ : (Q →₀ ℤ) →+ ((W →₀ ℤ) ⧸ L) := ⟨⟨fun f ↦ ∑ q : Q, f q • QuotientAddGroup.mk (Finsupp.single (rep q).1 1), by simp⟩, fun f₁ f₂ ↦ by simp only [Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩; let fQ : (Q →₀ ℤ) →+ AddCircle (1 : ℚ) := ⟨⟨fun f ↦ (((f (Quotient.mk S_r w₀) : ℤ) : ℚ) / (e : ℚ) : AddCircle (1 : ℚ)), by simp⟩, fun f₁ f₂ ↦ by simp only [Finsupp.coe_add, Pi.add_apply, Int.cast_add, add_div, AddCircle.coe_add]⟩; have hker_le : gQ.ker ≤ fQ.ker := fun f hf ↦ (AddCircle.coe_intCast_div_natCast_eq_zero_iff Nat.card_pos.ne' _).mpr (hclaim70 f hf _); let S_J : AddSubgroup ((W →₀ ℤ) ⧸ L) := gQ.range; let ψ₀ : S_J →+ AddCircle (1 : ℚ) := (QuotientAddGroup.lift gQ.ker fQ hker_le).comp (QuotientAddGroup.quotientKerEquivRange gQ).symm.toAddMonoidHom; obtain ⟨ψ_M, hψ_M⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle S_J.subtype Subtype.val_injective ψ₀; let ψ_A : (W →₀ ℤ) →+ AddCircle (1 : ℚ) := ψ_M.comp (QuotientAddGroup.mk' L)
  have hψ₀_at : ∀ q : Q, ψ_A (Finsupp.single (rep q).1 1) = if q = Quotient.mk S_r w₀ then (((1 : ℚ) / (e : ℚ) : ℚ) : AddCircle (1 : ℚ)) else 0 := fun q ↦ by
    have hgq : gQ (Finsupp.single q 1) = QuotientAddGroup.mk (Finsupp.single (rep q).1 1) := (by change ∑ q' : Q, (Finsupp.single q (1 : ℤ)) q' • QuotientAddGroup.mk (Finsupp.single (rep q').1 1) = _; rw [Finset.sum_eq_single q (fun q' _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ q) h)]; simp)
    have h1 := DFunLike.congr_fun hψ_M ⟨gQ (Finsupp.single q 1), ⟨Finsupp.single q 1, rfl⟩⟩; have h2 : ψ₀ ⟨gQ (Finsupp.single q 1), ⟨Finsupp.single q 1, rfl⟩⟩ = fQ (Finsupp.single q 1) := (by dsimp only [ψ₀]; rw [AddMonoidHom.comp_apply]; have heq : (⟨gQ (Finsupp.single q 1), ⟨Finsupp.single q 1, rfl⟩⟩ : S_J) = QuotientAddGroup.quotientKerEquivRange gQ (QuotientAddGroup.mk (Finsupp.single q 1)) := rfl; rw [heq]; change QuotientAddGroup.lift gQ.ker fQ hker_le ((QuotientAddGroup.quotientKerEquivRange gQ).symm (QuotientAddGroup.quotientKerEquivRange gQ _)) = _; rw [AddEquiv.symm_apply_apply]; rfl)
    change ψ_M (QuotientAddGroup.mk (Finsupp.single (rep q).1 1)) = _; rw [← hgq]; have hsub_app : ψ_M (gQ (Finsupp.single q 1)) = (ψ_M.comp S_J.subtype) ⟨gQ (Finsupp.single q 1), ⟨Finsupp.single q 1, rfl⟩⟩ := rfl
    rw [hsub_app, h1, h2]; dsimp only [fQ]; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_apply]; split_ifs with hq <;> simp
  have hψ_w₀ : ψ_A (Finsupp.single w₀.1 1) = (((1 : ℚ) / (e : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by simpa [hrep_w₀] using hψ₀_at (Quotient.mk S_r w₀)
  have hψ_cw₀ : ψ_A (Finsupp.single (gW c w₀.1) 1) = ((((-1 : ℚ) / (e : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by have hmemL : Finsupp.single w₀.1 1 + Finsupp.single (gW c w₀.1) 1 ∈ L := AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨Finsupp.single w₀.1 1, by rw [hgAct_single]⟩); have hsum0 : ψ_A (Finsupp.single w₀.1 1 + Finsupp.single (gW c w₀.1) 1) = 0 := (by change ψ_M (QuotientAddGroup.mk _) = 0; rw [(QuotientAddGroup.eq_zero_iff _).mpr hmemL, map_zero]); have hsum0' := eq_neg_of_add_eq_zero_right (by rwa [map_add, hψ_w₀] at hsum0); rw [hsum0', ← AddCircle.coe_neg]; congr 1; ring
  have hψ_other : ∀ p : Jset, p ≠ w₀ → p ≠ gJ w₀ → ψ_A (Finsupp.single p.1 1) = 0 := fun p hp1 hp2 ↦ by
    have hmk : Quotient.mk S_r p ≠ Quotient.mk S_r w₀ := fun h ↦ by rcases Quotient.exact h with heq | heq; { exact hp1 heq }; { exact hp2 heq }
    rcases Quotient.exact (hrep_mk (Quotient.mk S_r p)) with hq | hq; { have h1 := hψ₀_at (Quotient.mk S_r p); simp only [hmk, ↓reduceIte] at h1; rw [hq] at h1; exact h1 }; { have hq_inv : gW c (rep (Quotient.mk S_r p)).1 = p.1 := (by rw [hq]; exact Subtype.ext (by change actPlace c (actPlace c _) = _; rw [← actPlace_mul, hc_sq, actPlace_one])); have hmemL : Finsupp.single (rep (Quotient.mk S_r p)).1 1 + Finsupp.single p.1 1 ∈ L := AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨Finsupp.single (rep (Quotient.mk S_r p)).1 1, by rw [hgAct_single, hq_inv]⟩); have hsum0 : ψ_A (Finsupp.single (rep (Quotient.mk S_r p)).1 1 + Finsupp.single p.1 1) = 0 := (by change ψ_M (QuotientAddGroup.mk _) = 0; rw [(QuotientAddGroup.eq_zero_iff _).mpr hmemL, map_zero]); have h1 := hψ₀_at (Quotient.mk S_r p); simp only [hmk, ↓reduceIte] at h1; rw [map_add, h1, zero_add] at hsum0; exact hsum0 }
  let φ_c (p : W) : ℚ := if p = w₀.1 then 1 / (e : ℚ) else if p = gW c w₀.1 then -1 / (e : ℚ) else if p.1.under (𝓞 F) ∈ Sig_ℓ then 0 else (QuotientAddGroup.mk_surjective (ψ_A (Finsupp.single p 1))).choose; have hφ_c (p : W) : (φ_c p : AddCircle (1 : ℚ)) = ψ_A (Finsupp.single p 1) := by dsimp only [φ_c]; split_ifs with h1 h2 h3; { rw [h1, hψ_w₀] }; { rw [h2, hψ_cw₀] }; { exact (hψ_other ⟨p, (hJ_mem p).mpr h3⟩ (fun h ↦ h1 (congrArg Subtype.val h)) (fun h ↦ h2 (congrArg Subtype.val h))).symm }; { exact (QuotientAddGroup.mk_surjective (ψ_A (Finsupp.single p 1))).choose_spec }
  let φ : (W →₀ ℤ) →+ ℚ := (Finsupp.linearCombination ℤ φ_c).toAddMonoidHom; have hφ_mod (a : W →₀ ℤ) : (φ a : AddCircle (1 : ℚ)) = ψ_A a := by
    induction a using Finsupp.induction_linear with | zero => simp | add x y hx hy => rw [map_add, AddCircle.coe_add, hx, hy, map_add] | single p k => change ((Finsupp.linearCombination ℤ φ_c (Finsupp.single p k) : ℚ) : AddCircle (1 : ℚ)) = _; rw [Finsupp.linearCombination_single, AddCircle.coe_zsmul, hφ_c, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hφ_L (a : W →₀ ℤ) (ha : a ∈ L) : ∃ n : ℤ, (n : ℚ) = φ a := (addCircle_coe_eq_zero_iff_exists_int _).mp (by rw [hφ_mod]; change ψ_M (QuotientAddGroup.mk a) = 0; rw [(QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero])
  let Φ : Additive (smoothUnits F H D.T) →+ ℤ := ⟨⟨fun u ↦ (hφ_L (divMap u) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ⟨u, rfl⟩))).choose, Int.cast_injective (α := ℚ) (by rw [(hφ_L (divMap 0) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ⟨0, rfl⟩))).choose_spec, map_zero, map_zero, Int.cast_zero])⟩, fun u v ↦ Int.cast_injective (α := ℚ) (by rw [Int.cast_add, (hφ_L _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ⟨u + v, rfl⟩))).choose_spec, (hφ_L _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ⟨u, rfl⟩))).choose_spec, (hφ_L _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ⟨v, rfl⟩))).choose_spec, map_add, map_add])⟩
  let b (q : HeightOneSpectrum (𝓞 H)) : ℤ := if hq : ∃ _ : q ∉ 𝔪.support, q.under (𝓞 F) ∉ Sig_ℓ then (hφ_L (nI (Finsupp.single ⟨q, hq.1⟩ 1)) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩))).choose else 0; let eS := (selmerRep F H Sig_ℓ D.T).asModuleEquiv; refine ⟨eS.symm (QuotientAddGroup.mk Φ), eS.injective ?_⟩
  have hL_eS : eS (placeLatticeToSelmer F H Sig_ℓ D.T (eY.symm (MonoidAlgebra.single (Sum.inr w) 1 - MonoidAlgebra.single (Sum.inr (c • w)) 1))) = QuotientAddGroup.mk (mkDivisorFunctional F H D.T (Pi.single w.1 1 - Pi.single (c • w).1 1)) := by
    simp only [placeLatticeToSelmer, LinearMap.coe_mk, AddHom.coe_mk, map_sub]; rw [eS.apply_symm_apply, eY.apply_symm_apply]; change (Finsupp.linearCombination ℤ _) (Finsupp.single (Sum.inr w) 1) - (Finsupp.linearCombination ℤ _) (Finsupp.single (Sum.inr (c • w)) 1) = _; rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_zsmul, one_zsmul, ← QuotientAddGroup.mk_sub]; congr 1; ext u; set u₀ := Additive.toMul u; have hfa : (Function.support fun q ↦ ((Pi.single w.1 (1 : ℤ) : _ → ℤ) q) * placeOrd q u₀.1).Finite := (hasFiniteSupport_placeOrd u₀.1).subset fun q hq h0 ↦ hq (by simp [h0]); have hfb : (Function.support fun q ↦ ((Pi.single (c • w).1 (1 : ℤ) : _ → ℤ) q) * placeOrd q u₀.1).Finite := (hasFiniteSupport_placeOrd u₀.1).subset fun q hq h0 ↦ hq (by simp [h0]); change mkDivisorFunctional F H D.T (Pi.single w.1 1) (Additive.ofMul u₀) - mkDivisorFunctional F H D.T (Pi.single (c • w).1 1) (Additive.ofMul u₀) = mkDivisorFunctional F H D.T (Pi.single w.1 1 - Pi.single (c • w).1 1) (Additive.ofMul u₀); rw [mkDivisorFunctional_apply, mkDivisorFunctional_apply, mkDivisorFunctional_apply, ← finsum_sub_distrib hfa hfb]; exact finsum_congr fun q ↦ by dsimp; ring
  have hR_eS : eS (TauCeti.subgroupCharSum (1 : G →* ℤ) I • eS.symm (QuotientAddGroup.mk Φ)) = QuotientAddGroup.mk (∑ σ : I, rawSelmerAct F H D.T σ.1 Φ) := by rw [TauCeti.subgroupCharSum_def, Finset.sum_smul, map_sum, QuotientAddGroup.mk_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul, eS.apply_symm_apply]; rfl
  rw [hL_eS, hR_eS, QuotientAddGroup.eq]; refine ⟨b, fun q hq ↦ ?_, AddMonoidHom.ext fun u ↦ ?_⟩
  · dsimp only [b]; split_ifs with hq'; { rcases hq with hq | ⟨v, hv, hlo⟩; { exact absurd hq hq'.1 }; { exact absurd ((HeightOneSpectrum.ext hlo.over.symm : q.under (𝓞 F) = v) ▸ hv) hq'.2 } }; { rfl }
  · set u₀ := Additive.toMul u
    have hsum_val : (∑ σ : I, rawSelmerAct F H D.T σ.1 Φ) (Additive.ofMul u₀) - mkDivisorFunctional F H D.T (Pi.single w.1 1 - Pi.single (c • w).1 1) (Additive.ofMul u₀) = mkDivisorFunctional F H D.T b (Additive.ofMul u₀) := by
      apply Int.cast_injective (α := ℚ)
      have hLHS1 : (((∑ σ : I, rawSelmerAct F H D.T σ.1 Φ) (Additive.ofMul u₀) : ℤ) : ℚ) = φ (nI (divMap (Additive.ofMul u₀))) := by have hsum_h : ∀ s : Finset I, (∑ σ ∈ s, rawSelmerAct F H D.T σ.1 Φ) (Additive.ofMul u₀) = ∑ σ ∈ s, rawSelmerAct F H D.T σ.1 Φ (Additive.ofMul u₀) := fun s ↦ (by induction s using Finset.induction_on with | empty => rfl | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih]); rw [hsum_h Finset.univ, Int.cast_sum]; have hterm : ∀ σ : I, ((rawSelmerAct F H D.T σ.1 Φ (Additive.ofMul u₀) : ℤ) : ℚ) = φ (gAct σ⁻¹.1 (divMap (Additive.ofMul u₀))) := fun σ ↦ (by let v : Additive (smoothUnits F H D.T) := Additive.ofMul (mapSmoothUnit D.T σ⁻¹.1 u₀); dsimp only [rawSelmerAct, Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [hdiv_gAct]; exact (hφ_L (divMap v) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ⟨v, rfl⟩))).choose_spec); simp_rw [hterm, ← map_sum]; congr 1; exact Fintype.sum_equiv (Equiv.inv I) _ _ fun σ ↦ rfl
      let Su : Finset W := (divMap (Additive.ofMul u₀)).support ∪ {w₀.1, gW c w₀.1}; have hdiv_sum : divMap (Additive.ofMul u₀) = ∑ p ∈ Su, placeOrd p.1 u₀.1 • Finsupp.single p 1 := by nth_rw 1 [← Finsupp.sum_single (divMap (Additive.ofMul u₀))]; rw [Finsupp.sum, Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, Finsupp.single_zero]]; exact Finset.sum_congr rfl fun p _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
      have hnI_single_Sig : ∀ p : Jset, nI (Finsupp.single p.1 1) = e • Finsupp.single p.1 1 := fun p ↦ by change ∑ σ : I, gAct σ.1 (Finsupp.single p.1 1) = _; have hterm : ∀ σ : I, gAct σ.1 (Finsupp.single p.1 (1 : ℤ)) = Finsupp.single p.1 1 := fun σ ↦ (by rw [hgAct_single]; congr 2; exact Subtype.ext (hSig_fix _ ((hJ_mem _).mp p.2) σ.1 σ.2)); simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
      have hcw_eq : (c • w).1 = (gW c w₀.1).1 := val_smul_primesAbove F H Sig_ℓ c w; have hw_ne_cw : w₀.1 ≠ gW c w₀.1 := fun h ↦ hSig_c_ne w.1 wSig (congrArg Subtype.val h.symm)
      have hLHS2 : ((mkDivisorFunctional F H D.T (Pi.single w.1 1 - Pi.single (c • w).1 1) (Additive.ofMul u₀) : ℤ) : ℚ) = ∑ p ∈ Su, (placeOrd p.1 u₀.1 : ℚ) * (if p = w₀.1 then 1 else if p = gW c w₀.1 then -1 else 0) := by
        have hfa : (Function.support fun q ↦ ((Pi.single w.1 (1 : ℤ) : _ → ℤ) q) * placeOrd q u₀.1).Finite := (hasFiniteSupport_placeOrd u₀.1).subset fun q hq h0 ↦ hq (by simp [h0]); have hfb : (Function.support fun q ↦ ((Pi.single (c • w).1 (1 : ℤ) : _ → ℤ) q) * placeOrd q u₀.1).Finite := (hasFiniteSupport_placeOrd u₀.1).subset fun q hq h0 ↦ hq (by simp [h0]); have hw1 : (∑ᶠ q, (Pi.single w.1 (1 : ℤ) : _ → ℤ) q * placeOrd q u₀.1) = placeOrd w.1 u₀.1 := (by rw [finsum_eq_single _ w.1 (fun q hq ↦ by simp [Pi.single_eq_of_ne hq]), Pi.single_eq_same, one_mul]); have hcw1 : (∑ᶠ q, (Pi.single (c • w).1 (1 : ℤ) : _ → ℤ) q * placeOrd q u₀.1) = placeOrd (c • w).1 u₀.1 := (by rw [finsum_eq_single _ (c • w).1 (fun q hq ↦ by simp [Pi.single_eq_of_ne hq]), Pi.single_eq_same, one_mul]); have hm1 : mkDivisorFunctional F H D.T (Pi.single w.1 1 - Pi.single (c • w).1 1) (Additive.ofMul u₀) = placeOrd w.1 u₀.1 - placeOrd (c • w).1 u₀.1 := (by rw [mkDivisorFunctional_apply]; simp only [Pi.sub_apply, sub_mul]; rw [finsum_sub_distrib hfa hfb, hw1, hcw1]); have hsub_sum : ∑ p ∈ ({w₀.1, gW c w₀.1} : Finset W), (placeOrd p.1 u₀.1 : ℚ) * (if p = w₀.1 then 1 else if p = gW c w₀.1 then -1 else 0) = ∑ p ∈ Su, (placeOrd p.1 u₀.1 : ℚ) * (if p = w₀.1 then 1 else if p = gW c w₀.1 then -1 else 0) := Finset.sum_subset Finset.subset_union_right (fun p _ hp ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp; simp [hp.1, hp.2]); rw [hm1, Int.cast_sub, ← hsub_sum, Finset.sum_pair hw_ne_cw]; simp [hw_ne_cw.symm, hcw_eq, w₀, sub_eq_add_neg]
      have hRHS : ((mkDivisorFunctional F H D.T b (Additive.ofMul u₀) : ℤ) : ℚ) = ∑ p ∈ Su, (placeOrd p.1 u₀.1 : ℚ) * (b p.1 : ℚ) := by have hfin : (Function.support fun q ↦ b q * placeOrd q u₀.1).Finite := (hasFiniteSupport_placeOrd u₀.1).subset fun q hq h0 ↦ hq (by simp [h0]); have hsupp_sub : (Function.support fun q ↦ b q * placeOrd q u₀.1) ⊆ (Su.image Subtype.val : Set _) := fun q hq ↦ (by have hqm : q ∉ 𝔪.support := fun hm ↦ hq (by have hb0 : b q = 0 := (by dsimp only [b]; split_ifs with h; { exact absurd hm h.1 }; { rfl }); simp [hb0]); exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hqm⟩, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr fun h0 ↦ hq (by change b q * divMap (Additive.ofMul u₀) ⟨q, hqm⟩ = 0; rw [h0, mul_zero])), rfl⟩)); rw [mkDivisorFunctional_apply, finsum_eq_sum _ hfin, Finset.sum_subset (fun q hq ↦ Finset.mem_coe.mp (hsupp_sub (hfin.mem_toFinset.mp hq))) (fun q _ hnq ↦ by by_contra hne; exact hnq (hfin.mem_toFinset.mpr hne)), Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Int.cast_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [Int.cast_mul, mul_comm]
      rw [Int.cast_sub, hLHS1, hLHS2, hRHS, hdiv_sum, map_sum, map_sum]; simp_rw [map_zsmul, zsmul_eq_mul]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← mul_sub]; congr 1
      by_cases h1 : p = w₀.1; { subst h1; have hb0 : b w₀.1 = 0 := (by dsimp only [b]; split_ifs with h; { exact absurd wSig h.2 }; { rfl }); rw [hnI_single_Sig w₀, map_nsmul, nsmul_eq_mul]; dsimp only [φ]; rw [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single]; simp [φ_c, hb0] }; by_cases h2 : p = gW c w₀.1; { subst h2; have hb0 : b (gW c w₀.1) = 0 := (by dsimp only [b]; split_ifs with h; { exact absurd ((hJ_mem _).mp (gJ w₀).2) h.2 }; { rfl }); rw [hnI_single_Sig (gJ w₀), map_nsmul, nsmul_eq_mul]; dsimp only [φ]; rw [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single]; dsimp only [φ_c, gJ]; simp only [h1, hb0, ↓reduceIte]; rw [one_zsmul, mul_div_cancel₀ _ he_q]; norm_num }; by_cases h3 : p.1.under (𝓞 F) ∈ Sig_ℓ; { have hb0 : b p.1 = 0 := (by dsimp only [b]; split_ifs with h; { exact absurd h3 h.2 }; { rfl }); rw [hnI_single_Sig ⟨p, (hJ_mem p).mpr h3⟩, map_nsmul, nsmul_eq_mul]; dsimp only [φ]; rw [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single]; dsimp only [φ_c]; simp [h1, h2, h3, hb0] }; { simp only [h1, h2, ↓reduceIte, sub_zero]; dsimp only [b]; rw [dite_eq_left_of_eq_true (eq_true ⟨p.2, h3⟩)]; exact ((hφ_L (nI (Finsupp.single p 1)) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩))).choose_spec).symm }
    change -(mkDivisorFunctional F H D.T (Pi.single w.1 1 - Pi.single (c • w).1 1) (Additive.ofMul u₀)) + (∑ σ : I, rawSelmerAct F H D.T σ.1 Φ) (Additive.ofMul u₀) = mkDivisorFunctional F H D.T b (Additive.ofMul u₀); rw [neg_add_eq_sub]; exact hsum_val

/-- **Dasgupta–Kakde Lemma 5.5** (`bs-refs/dk.txt` L1864–1868): when `I ≠ ⊥` is an `ℓ`-subgroup
contained in the inertia group of every prime above `Sig_ℓ`, `selmerToRayDualT` induces an
`R_I`-linear isomorphism `R_I ⊗ Sel_{Sram}^T(H) ≃ R_I ⊗ Cl^T(H)^∨`. -/
theorem selmerToRayDualT_chiComponentModNorm_bijective
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (I : Subgroup (H ≃ₐ[F] H)) (hI_ne : I ≠ ⊥) (hI_ell : IsPGroup ℓ I)
    (hI_inertia : ∀ v ∈ sigmaEll F H Sram G', ∀ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H)) :
    let R_I := chiComponentModNorm O (H ≃ₐ[F] H) G' χ I
    Function.Bijective ((selmerToRayDualT F H Sram D.T D.hT_cond1).baseChange R_I) := by
  classical
  let G := H ≃ₐ[F] H; let c := cmConjAut F H; let Sig_ℓ := sigmaEll F H Sram G'; have hsub : Sig_ℓ ⊆ Sram := Finset.filter_subset _ _; let R := chiComponent O G G' χ; let R_I := chiComponentModNorm O G G' χ I; let R₀ := minusGroupRing O G c; let hcG' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index
  let _ : Algebra R₀ R := (minusGroupRingToChi hcG' χ hχ_odd).toRingHom.toAlgebra; have _ : IsScalarTower (MonoidAlgebra ℤ G) R₀ R := algebra_minusGroupRing_chiComponent F H O D.hℓ_odd G' hG'_index χ hχ_odd
  have _ : IsScalarTower (MonoidAlgebra ℤ G) R R_I := IsScalarTower.of_algebraMap_eq fun z ↦ by rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R_I]; rfl
  have _ : IsScalarTower (MonoidAlgebra ℤ G) R₀ R_I := IsScalarTower.of_algebraMap_eq fun z ↦ by rw [IsScalarTower.algebraMap_apply R₀ R R_I, ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) R₀ R]; exact (IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) R R_I z).symm
  have _ : Module.Flat ℤ O := moduleFlat_int_of_isDVR_padicInt ℓ O; have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O
  have hST : Disjoint Sram D.T := disjoint_sram_T F H D Sram hSram; have hSigT : Disjoint Sig_ℓ D.T := Finset.disjoint_of_subset_left hsub hST
  have hdep_bij : Function.Bijective ((selmerDepletionMap F H hsub D.T).baseChange R_I) := by
    let fR := (selmerDepletionMap F H hsub D.T).baseChange R; have hfR : Function.Bijective fR := selmerDepletion_sigmaEll_chiComponent_bijective F H D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd
    let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R R_I R_I (SelmerModule F H Sram D.T); let eS₀ := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R R_I R_I (SelmerModule F H Sig_ℓ D.T)
    have hcomp_t : ∀ t, eS₀ ((fR.lTensor R_I) t) = ((selmerDepletionMap F H hsub D.T).baseChange R_I) (eS t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with | tmul r u => { induction u using TensorProduct.inductionOn with | tmul s y => dsimp only [eS, eS₀, fR]; rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul] | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂] } | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hcomp : ⇑((selmerDepletionMap F H hsub D.T).baseChange R_I) = eS₀ ∘ (fR.lTensor R_I) ∘ eS.symm := funext fun x ↦ by have h := hcomp_t (eS.symm x); rw [eS.apply_symm_apply] at h; exact h.symm
    rw [hcomp]; exact eS₀.bijective.comp (((LinearEquiv.ofBijective fR hfR).lTensor R_I).bijective.comp eS.symm.bijective)
  change Function.Bijective ((selmerToRayDualT F H Sram D.T D.hT_cond1).baseChange R_I); rw [← selmerToRayDualT_comp_depletion F H hsub D.hT_cond1, LinearMap.baseChange_comp, LinearMap.coe_comp]; refine Function.Bijective.comp ?_ hdep_bij
  let π := selmerToRayDualT F H Sig_ℓ D.T D.hT_cond1; let ι := placeLatticeToSelmer F H Sig_ℓ D.T; have hsurj_R₀ := selmerToRayDualT_baseChange_surjective F H Sig_ℓ D.T D.hT_cond1 O h2O; have hex_R₀ := exact_placeLatticeToSelmer_selmerToRayDualT F H Sig_ℓ D.T hSigT D.hT_cond1 O h2O
  have hcancel : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) M] [Module (MonoidAlgebra ℤ G) N] (f : M →ₗ[MonoidAlgebra ℤ G] N) (t : R_I ⊗[R₀] (R₀ ⊗[MonoidAlgebra ℤ G] M)), TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R_I R_I N (((f.baseChange R₀).lTensor R_I) t) = f.baseChange R_I (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R_I R_I M t) := fun f t ↦ by
    induction t using TensorProduct.inductionOn with | tmul _ u => { induction u using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂] } | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  let eY := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R_I R_I (placeLatticeModule F H ∅ Sig_ℓ); let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R_I R_I (SelmerModule F H Sig_ℓ D.T); let eV := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R_I R_I (tauCetiRayDualModuleT F H D.T)
  have hsurj : Function.Surjective (π.baseChange R_I) := fun v ↦ by obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective R_I hsurj_R₀ (eV.symm v); exact ⟨eS t, by rw [← hcancel π, ht, eV.apply_symm_apply]⟩
  have hex : Function.Exact (ι.baseChange R_I) (π.baseChange R_I) := fun x ↦ by
    rw [show π.baseChange R_I x = 0 ↔ (π.baseChange R₀).lTensor R_I (eS.symm x) = 0 by rw [← eV.map_eq_zero_iff, hcancel π, eS.apply_symm_apply], lTensor_exact R_I hex_R₀ hsurj_R₀ (eS.symm x)]; exact ⟨fun ⟨y, hy⟩ ↦ ⟨eY y, by rw [← hcancel ι, hy, eS.apply_symm_apply]⟩, fun ⟨y, hy⟩ ↦ ⟨eY.symm y, eS.injective (by rw [hcancel ι, eY.apply_symm_apply, hy, eS.apply_symm_apply])⟩⟩
  have hzero : ι.baseChange R_I = 0 := by
    let ePl := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ Sig_ℓ)).asModuleEquiv; let _ : Fintype I := Fintype.ofFinite I; let N_I : MonoidAlgebra ℤ G := TauCeti.subgroupCharSum (1 : G →* ℤ) I
    have hNI_zero : algebraMap (MonoidAlgebra ℤ G) R_I N_I = 0 := by rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) R R_I]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hc_neg : algebraMap (MonoidAlgebra ℤ G) R_I (MonoidAlgebra.single c (1 : ℤ)) = -1 := by rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) R₀ R_I, ← map_one (algebraMap R₀ R_I), ← map_neg (algebraMap R₀ R_I)]; congr 1; rw [← add_eq_zero_iff_eq_neg, ← map_one (algebraMap (MonoidAlgebra ℤ G) R₀), MonoidAlgebra.one_def, ← map_add]; change Ideal.Quotient.mk _ _ = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; apply Ideal.subset_span; simp [add_comm]
    obtain ⟨u2, hu2⟩ : IsUnit (2 : R_I) := by simpa only [map_ofNat] using h2O.map ((algebraMap (MonoidAlgebra O G) R_I).comp (algebraMap O (MonoidAlgebra O G)))
    apply LinearMap.ext; intro z; rw [LinearMap.zero_apply]; induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | tmul r y =>
      rw [LinearMap.baseChange_tmul, ← ePl.symm_apply_apply y]; induction ePl y using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ h₁ h₂ => rw [map_add, map_add, TensorProduct.tmul_add, h₁, h₂, add_zero]
      | single p k =>
        have hs : ePl.symm (MonoidAlgebra.single p k) = k • ePl.symm (MonoidAlgebra.single p 1) := (by apply ePl.injective; simp [MonoidAlgebra.smul_single])
        have hzsm : ∀ a : SelmerModule F H Sig_ℓ D.T, r ⊗ₜ[MonoidAlgebra ℤ G] (k • a) = k • (r ⊗ₜ[MonoidAlgebra ℤ G] a) := fun a ↦ map_zsmul (TensorProduct.mk (MonoidAlgebra ℤ G) R_I (SelmerModule F H Sig_ℓ D.T) r).toAddMonoidHom k a
        rw [hs, map_zsmul, hzsm]; suffices r ⊗ₜ[MonoidAlgebra ℤ G] ι (ePl.symm (MonoidAlgebra.single p 1)) = 0 by rw [this, zsmul_zero]
        rcases p with ⟨_, hw⟩ | w₀; { simp [infPlacesAbove] at hw }; obtain ⟨x, hx⟩ := placeLattice_sub_conj_mem_norm_smul_selmer F H D Sram hSram G' hG'_coprime hG'_index I hI_ne hI_ell hI_inertia w₀
        have hcw_act : ePl.symm (MonoidAlgebra.single (Sum.inr (c • w₀)) 1) = (MonoidAlgebra.single c (1 : ℤ)) • ePl.symm (MonoidAlgebra.single (Sum.inr w₀) 1) := by apply ePl.injective; rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul, ePl.apply_symm_apply, ePl.apply_symm_apply]; exact (Representation.ofMulAction_single c (Sum.inr w₀) 1).symm
        have hdiff : r ⊗ₜ[MonoidAlgebra ℤ G] ι (ePl.symm (MonoidAlgebra.single (Sum.inr w₀) 1 - MonoidAlgebra.single (Sum.inr (c • w₀)) 1)) = (2 : R_I) • (r ⊗ₜ[MonoidAlgebra ℤ G] ι (ePl.symm (MonoidAlgebra.single (Sum.inr w₀) 1))) := by rw [map_sub, map_sub, hcw_act, map_smul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul, Algebra.smul_def, hc_neg, neg_one_mul, TensorProduct.neg_tmul, sub_neg_eq_add, ← two_smul R_I]
        have h2z : (2 : R_I) • (r ⊗ₜ[MonoidAlgebra ℤ G] ι (ePl.symm (MonoidAlgebra.single (Sum.inr w₀) 1))) = 0 := by rw [← hdiff, hx, ← TensorProduct.smul_tmul, Algebra.smul_def, hNI_zero, zero_mul, TensorProduct.zero_tmul]
        rw [← one_smul R_I (r ⊗ₜ[MonoidAlgebra ℤ G] ι (ePl.symm (MonoidAlgebra.single (Sum.inr w₀) 1))), ← Units.inv_mul u2, mul_smul, hu2, h2z, smul_zero]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, hsurj⟩; obtain ⟨y, rfl⟩ := (hex x).mp hx; rw [hzero, LinearMap.zero_apply]

end Lemma55

end Lib.BrumerStark.ClassNumber
