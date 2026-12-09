module

public import Lib.BrumerStark.Selmer.DepletionShiftMap
public import Lib.BrumerStark.Selmer.Finite
public import Lib.BrumerStark.Selmer.ToRayDualMap
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Selmer.PlaceLatticeInjective
import Lib.BrumerStark.Selmer.ToRayDual
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Dasgupta–Kakde Lemmas 3.2 and 4.3: Trivial Zeros and Depletion / Smoothing Shifts
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Classical Pointwise

namespace Lib.BrumerStark

section Lemma43And32

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma mem_primesAbove_iff {S : Finset (HeightOneSpectrum (𝓞 F))} (w : HeightOneSpectrum (𝓞 H)) :
    w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))) ↔ w.under (𝓞 F) ∈ S := by simp

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma under_smul_primesAbove {S : Finset (HeightOneSpectrum (𝓞 F))} (σ : H ≃ₐ[F] H)
    (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _))) : (σ • w).1.under (𝓞 F) = w.1.under (𝓞 F) := by
  apply HeightOneSpectrum.ext; ext x
  rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, Ideal.mem_comap, val_smul_primesAbove, asIdeal_actPlace,
    Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective]
  have hf : ∀ y : 𝓞 F, (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (algebraMap (𝓞 F) (𝓞 H) y) = algebraMap (𝓞 F) (𝓞 H) y := fun y ↦ RingOfIntegers.ext (σ.commutes (y : F))
  exact ⟨fun ⟨_, hz, heq⟩ ↦ (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective (heq.trans (hf x).symm) ▸ hz, fun hx ↦ ⟨_, hx, hf x⟩⟩

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma placeLattice_ext {U : Finset (HeightOneSpectrum (𝓞 F))} {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) M]
    (f g : placeLatticeModule F H ∅ U →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M)
    (h : ∀ w : PlacesAbove F H ∅ U, f ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm (MonoidAlgebra.single w 1)) = g ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm (MonoidAlgebra.single w 1))) : f = g := by
  let e := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ U)).asModuleEquiv
  ext x; rw [← e.symm_apply_apply x]; induction e x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single w k => have hs : e.symm (MonoidAlgebra.single w k) = k • e.symm (MonoidAlgebra.single w 1) := by { apply e.injective; simp [MonoidAlgebra.smul_single] }; rw [hs, map_zsmul, map_zsmul, h w]

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private def placeLatticeAddMap {U V : Finset (HeightOneSpectrum (𝓞 F))} (b : PlacesAbove F H ∅ U → MonoidAlgebra ℤ (PlacesAbove F H ∅ V))
    (hb : ∀ (g : H ≃ₐ[F] H) x, b (g • x) = Representation.ofMulAction ℤ (H ≃ₐ[F] H) _ g (b x)) :
    placeLatticeModule F H ∅ U →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ V :=
  let G := H ≃ₐ[F] H; let eU := (Representation.ofMulAction ℤ G _).asModuleEquiv; let eV := (Representation.ofMulAction ℤ G _).asModuleEquiv
  let fRaw := (Finsupp.linearCombination ℤ b).toAddMonoidHom.comp (MonoidAlgebra.coeffAddEquiv : MonoidAlgebra ℤ _ ≃+ (_ →₀ ℤ)).toAddMonoidHom
  { toFun := fun x ↦ eV.symm (fRaw (eU x)), map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun r x ↦ by
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        rw [RingHom.id_apply]; apply eV.injective; rw [eV.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul, eV.apply_symm_apply]
        induction eU x using MonoidAlgebra.induction_linear with
        | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | single p _ => have hs : ∀ q k, fRaw (MonoidAlgebra.single q k) = k • b q := fun q k ↦ by { change Finsupp.linearCombination ℤ b (Finsupp.single q k) = _; rw [Finsupp.linearCombination_single] }; rw [Representation.ofMulAction_single, hs, hs, map_zsmul, hb g p]
      | add _ _ ha hb' => rw [RingHom.id_apply] at ha hb' ⊢; rw [add_smul, map_add, map_add, map_add, ha, hb', add_smul]
      | smul _ _ ha => rw [RingHom.id_apply] at ha ⊢; rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc] }

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma placeLatticeAddMap_single {U V : Finset (HeightOneSpectrum (𝓞 F))} (b : PlacesAbove F H ∅ U → MonoidAlgebra ℤ (PlacesAbove F H ∅ V)) hb w :
    placeLatticeAddMap F H b hb ((Representation.ofMulAction ℤ _ _).asModuleEquiv.symm (MonoidAlgebra.single w 1)) = (Representation.ofMulAction ℤ _ _).asModuleEquiv.symm (b w) := by
  apply (Representation.ofMulAction ℤ _ _).asModuleEquiv.injective; change Finsupp.linearCombination ℤ b (Finsupp.single w 1) = _; rw [Finsupp.linearCombination_single, one_zsmul, LinearEquiv.apply_symm_apply]

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private def placeLatticeIncl {U V : Finset (HeightOneSpectrum (𝓞 F))} (hUV : U ⊆ V) : placeLatticeModule F H ∅ U →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ V :=
  placeLatticeAddMap F H (Sum.elim (fun ⟨_, hw⟩ ↦ False.elim (by simp [infPlacesAbove] at hw)) (fun w ↦ MonoidAlgebra.single (Sum.inr ⟨w.1, (mem_primesAbove_iff F H _).mpr (hUV ((mem_primesAbove_iff F H _).mp w.2))⟩) 1)) fun g p ↦ by
    rcases p with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    change Sum.elim _ _ (Sum.inr (g • w)) = _; rw [Sum.elim_inr, Sum.elim_inr, Representation.ofMulAction_single]
    let u : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) ↑V) := ⟨w.1, (mem_primesAbove_iff F H _).mpr (hUV ((mem_primesAbove_iff F H _).mp w.2))⟩
    change MonoidAlgebra.single (Sum.inr ⟨(g • w).1, _⟩) 1 = MonoidAlgebra.single (Sum.inr (g • u)) 1; congr 2; exact Subtype.ext ((val_smul_primesAbove F H U g w).trans (val_smul_primesAbove F H V g u).symm)

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private def placeLatticeProj (U V : Finset (HeightOneSpectrum (𝓞 F))) : placeLatticeModule F H ∅ V →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ U :=
  placeLatticeAddMap F H (Sum.elim (fun ⟨_, hw⟩ ↦ False.elim (by simp [infPlacesAbove] at hw)) (fun w ↦ if h : w.1.under (𝓞 F) ∈ U then MonoidAlgebra.single (Sum.inr ⟨w.1, (mem_primesAbove_iff F H _).mpr h⟩) 1 else 0)) fun g p ↦ by
    rcases p with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    have hu : (g • w).1.under (𝓞 F) ∈ U ↔ w.1.under (𝓞 F) ∈ U := by rw [under_smul_primesAbove F H g w]
    change (if h₀ : (g • w).1.under (𝓞 F) ∈ U then _ else _) = (Representation.ofMulAction ℤ _ _ g) (if h₀ : w.1.under (𝓞 F) ∈ U then _ else _)
    by_cases h : w.1.under (𝓞 F) ∈ U
    · simp only [hu.mpr h, h, ↓reduceDIte, Representation.ofMulAction_single]; let u : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) ↑U) := ⟨w.1, (mem_primesAbove_iff F H _).mpr h⟩
      change MonoidAlgebra.single (Sum.inr ⟨(g • w).1, _⟩) 1 = MonoidAlgebra.single (Sum.inr (g • u)) 1; congr 2; exact Subtype.ext ((val_smul_primesAbove F H V g w).trans (val_smul_primesAbove F H U g u).symm)
    · simp only [mt hu.mp h, h, ↓reduceDIte, map_zero]

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma placeLattice_split_eqs {S₁ S₂ S : Finset (HeightOneSpectrum (𝓞 F))} (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) (hdisj : Disjoint S₁ S₂) (hun : S₁ ∪ S₂ = S) :
    (placeLatticeProj F H S₁ S).comp (placeLatticeIncl F H h₁) = LinearMap.id ∧ (placeLatticeProj F H S₂ S).comp (placeLatticeIncl F H h₁) = 0 ∧
    (placeLatticeProj F H S₂ S).comp (placeLatticeIncl F H h₂) = LinearMap.id ∧ (placeLatticeIncl F H h₁).comp (placeLatticeProj F H S₁ S) + (placeLatticeIncl F H h₂).comp (placeLatticeProj F H S₂ S) = LinearMap.id := by
  refine ⟨placeLattice_ext F H _ _ fun w ↦ ?_, placeLattice_ext F H _ _ fun w ↦ ?_, placeLattice_ext F H _ _ fun w ↦ ?_, placeLattice_ext F H _ _ fun w ↦ ?_⟩
  · rcases w with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    rw [LinearMap.comp_apply, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr, placeLatticeProj, placeLatticeAddMap_single, Sum.elim_inr]; simp only [(mem_primesAbove_iff F H _).mp w.2, ↓reduceDIte, LinearMap.id_apply]
  · rcases w with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    rw [LinearMap.comp_apply, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr, placeLatticeProj, placeLatticeAddMap_single, Sum.elim_inr]; simp only [Finset.disjoint_left.mp hdisj ((mem_primesAbove_iff F H _).mp w.2), ↓reduceDIte, map_zero, LinearMap.zero_apply]
  · rcases w with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    rw [LinearMap.comp_apply, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr, placeLatticeProj, placeLatticeAddMap_single, Sum.elim_inr]; simp only [(mem_primesAbove_iff F H _).mp w.2, ↓reduceDIte, LinearMap.id_apply]
  · rcases w with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    have hws : w.1.under (𝓞 F) ∈ S₁ ∨ w.1.under (𝓞 F) ∈ S₂ := by rw [← Finset.mem_union, hun]; exact (mem_primesAbove_iff F H _).mp w.2
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, placeLatticeProj, placeLatticeProj, placeLatticeAddMap_single, placeLatticeAddMap_single, Sum.elim_inr, Sum.elim_inr]
    rcases hws with h1 | h2
    · simp only [h1, Finset.disjoint_left.mp hdisj h1, ↓reduceDIte, map_zero, add_zero, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr]
    · simp only [Finset.disjoint_right.mp hdisj h2, h2, ↓reduceDIte, map_zero, zero_add, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr]

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
private lemma placeLattice_singleton_equiv (v : HeightOneSpectrum (𝓞 F)) (hunram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nonempty ((MonoidAlgebra ℤ (H ≃ₐ[F] H) ⧸ Ideal.span {frobEulerFactor F H v}) ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ {v}) := by
  let G := H ≃ₐ[F] H; let eY := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ {v})).asModuleEquiv
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let w₀ : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let w₀' : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) ↑({v} : Finset _)) := ⟨w₀, (mem_primesAbove_iff F H _).mpr (Finset.mem_singleton.mpr (HeightOneSpectrum.ext hQlo.over.symm))⟩
  let p₀ : PlacesAbove F H ∅ {v} := Sum.inr w₀'; let σ_v := ideleClassArtinMap F H (primeIdeleClass F v)
  have : Q.IsPrime := hQp; have : Algebra.IsUnramifiedAt (𝓞 F) w₀.asIdeal := hunram Q hQp hQlo
  have hσ : IsArithFrobAt (𝓞 F) σ_v w₀.asIdeal := ideleClassArtinMap_isArithFrobAt H v w₀.asIdeal
  have hstab : Subgroup.zpowers σ_v = MulAction.stabilizer G w₀.asIdeal := Ideal.zpowers_eq_stabilizer_of_isArithFrobAt w₀.asIdeal hσ
  have htrans : ∀ p : PlacesAbove F H ∅ {v}, ∃ σ : G, σ • p₀ = p := fun p ↦ by
    rcases p with ⟨_, hw⟩ | ⟨w, hw⟩; · simp [infPlacesAbove] at hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal (Finset.mem_singleton.mp ((mem_primesAbove_iff F H _).mp hw)).symm⟩
    obtain ⟨σ, hσeq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w.asIdeal G
    exact ⟨σ, congrArg Sum.inr (Subtype.ext (HeightOneSpectrum.ext (by rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]; exact hσeq)))⟩
  let φ : MonoidAlgebra ℤ G →ₗ[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ {v} := LinearMap.toSpanSingleton (MonoidAlgebra ℤ G) _ (eY.symm (MonoidAlgebra.single p₀ 1))
  have hφ_of : ∀ g : G, φ (MonoidAlgebra.single g 1) = eY.symm (MonoidAlgebra.single (g • p₀) 1) := fun g ↦ by
    apply eY.injective; change eY (MonoidAlgebra.of ℤ G g • _) = _; rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul, eY.apply_symm_apply, Representation.ofMulAction_single, eY.apply_symm_apply]
  have hsurj : Function.Surjective φ := fun y ↦ by
    suffices h : ∃ r, φ r = y from h; rw [← eY.symm_apply_apply y]; induction eY y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero φ⟩ | add _ _ h₁ h₂ => obtain ⟨r₁, hr₁⟩ := h₁; obtain ⟨r₂, hr₂⟩ := h₂; exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, map_add]⟩
    | single p k => obtain ⟨σ, rfl⟩ := htrans p; refine ⟨MonoidAlgebra.single σ k, ?_⟩; have h2 : eY.symm (MonoidAlgebra.single (σ • p₀) k) = k • eY.symm (MonoidAlgebra.single (σ • p₀) 1) := by { apply eY.injective; simp [MonoidAlgebra.smul_single] }; rw [show MonoidAlgebra.single σ k = k • MonoidAlgebra.single σ (1 : ℤ) by simp [MonoidAlgebra.smul_single], map_zsmul, hφ_of σ, h2]
  let I : Ideal (MonoidAlgebra ℤ G) := Ideal.span {frobEulerFactor F H v}
  have hker : LinearMap.ker φ = I := by
    apply le_antisymm
    · intro r hr; let chooseσ := fun p ↦ (htrans p).choose
      let sAdd : placeLatticeModule F H ∅ {v} →+ (MonoidAlgebra ℤ G ⧸ I) := ((Finsupp.linearCombination ℤ fun p ↦ Ideal.Quotient.mk I (MonoidAlgebra.single (chooseσ p) (1 : ℤ))).toAddMonoidHom.comp (MonoidAlgebra.coeffAddEquiv : _ ≃+ (_ →₀ ℤ)).toAddMonoidHom).comp eY.toAddMonoidHom
      have hmk_σ : Ideal.Quotient.mk I (MonoidAlgebra.single σ_v (1 : ℤ)) = 1 := by symm; rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have hmk_nat : ∀ m : ℕ, Ideal.Quotient.mk I (MonoidAlgebra.single (σ_v ^ m) (1 : ℤ)) = 1 := fun m ↦ by induction m with | zero => simp; rfl | succ m ih => rw [pow_succ, show MonoidAlgebra.single (σ_v ^ m * σ_v) (1 : ℤ) = MonoidAlgebra.single (σ_v ^ m) 1 * MonoidAlgebra.single σ_v 1 by rw [MonoidAlgebra.single_mul_single, mul_one], map_mul, ih, hmk_σ, mul_one]
      have hs_comp : ∀ t, sAdd (φ t) = Ideal.Quotient.mk I t := fun t ↦ by
        induction t using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, hφ_of g]; change Finsupp.linearCombination ℤ _ (Finsupp.single (g • p₀) 1) = _; rw [Finsupp.linearCombination_single, one_zsmul]
          have hmem : g⁻¹ * chooseσ (g • p₀) ∈ Subgroup.zpowers σ_v := by
            rw [hstab, MulAction.mem_stabilizer_iff]; change (g⁻¹ * chooseσ (g • p₀)) • w₀'.1.asIdeal = w₀'.1.asIdeal; rw [← TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]
            exact congrArg (fun u : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) _) ↦ u.1.asIdeal) (Sum.inr.inj (show Sum.inr ((g⁻¹ * chooseσ (g • p₀)) • w₀') = Sum.inr w₀' by change (g⁻¹ * chooseσ (g • p₀)) • p₀ = p₀; rw [mul_smul, (htrans (g • p₀)).choose_spec, inv_smul_smul]))
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
          have hzk : Ideal.Quotient.mk I (MonoidAlgebra.single (σ_v ^ k) (1 : ℤ)) = 1 := by
            obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k; · simpa using hmk_nat m
            have hm1 : Ideal.Quotient.mk I (MonoidAlgebra.single (σ_v ^ (-(m : ℤ))) (1 : ℤ)) * Ideal.Quotient.mk I (MonoidAlgebra.single (σ_v ^ m) (1 : ℤ)) = 1 := by rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, zpow_neg, zpow_natCast, inv_mul_cancel]; rfl
            rwa [hmk_nat m, mul_one] at hm1
          rw [show chooseσ (g • p₀) = g * σ_v ^ k by rw [hk, mul_inv_cancel_left], show MonoidAlgebra.single (g * σ_v ^ k) (1 : ℤ) = MonoidAlgebra.single g 1 * MonoidAlgebra.single (σ_v ^ k) 1 by rw [MonoidAlgebra.single_mul_single, mul_one], map_mul, hzk, mul_one]
        | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add] | smul _ _ ha => rw [map_zsmul, map_zsmul, ha, map_zsmul]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hs_comp r, LinearMap.mem_ker.mp hr, map_zero])
    · refine Submodule.span_le.mpr ?_; rintro _ rfl; change φ (frobEulerFactor F H v) = 0
      rw [frobEulerFactor, map_sub, LinearMap.toSpanSingleton_apply, one_smul, hφ_of σ_v, sub_eq_zero, show σ_v • p₀ = p₀ from congrArg Sum.inr (Subtype.ext (HeightOneSpectrum.ext (by rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]; exact hσ.mem_stabilizer)))]
  exact ⟨(Submodule.quotEquivOfEq I (LinearMap.ker φ) hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
private lemma placeLattice_baseChange_qp (R : Type*) [CommRing R] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R]
    (D : Finset (HeightOneSpectrum (𝓞 F))) (hunram : ∀ v ∈ D, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    ∃ P : TauCeti.QuadraticPresentation R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ D), P.rel.det = ∏ v ∈ D, algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (frobEulerFactor F H v) := by
  let G := H ≃ₐ[F] H; induction D using Finset.induction_on with
  | empty =>
    have _ : Subsingleton (placeLatticeModule F H ∅ ∅) := ⟨fun a b ↦ (Representation.ofMulAction ℤ G _).asModuleEquiv.injective (MonoidAlgebra.ext (Finsupp.ext fun p ↦ by rcases p with ⟨_, hw⟩ | ⟨_, hw⟩ <;> simp [infPlacesAbove] at hw))⟩
    have _ : Subsingleton (R ⊗[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ ∅) := ⟨fun a b ↦ by
      have h0 : ∀ x : R ⊗[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ ∅, x = 0 := fun x ↦ by induction x using TensorProduct.inductionOn with | tmul _ m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero] | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [h0 a, h0 b]⟩
    exact ⟨TauCeti.QuadraticPresentation.ofSubsingleton, by
      have hdet1 : ∀ {n} (hn : n = 1) (A : Matrix (Fin n) (Fin n) R), A = 1 → A.det = 1 := by rintro _ rfl A rfl; exact Matrix.det_one
      rw [Finset.prod_empty]; exact hdet1 TauCeti.QuadraticPresentation.ofSubsingleton_size _ rfl⟩
  | @insert v D' hv ih =>
    obtain ⟨PD, hdetD⟩ := ih fun u hu ↦ hunram u (Finset.mem_insert_of_mem hu); obtain ⟨e_v⟩ := placeLattice_singleton_equiv F H v (hunram v (Finset.mem_insert_self v D'))
    let Pv := ((TauCeti.QuadraticPresentation.quotientSpanSingleton (frobEulerFactor F H v)).baseChange R).map (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) e_v)
    have hdetv : Pv.rel.det = algebraMap (MonoidAlgebra ℤ G) R (frobEulerFactor F H v) := by dsimp [Pv]; rw [TauCeti.QuadraticPresentation.map_rel, TauCeti.QuadraticPresentation.baseChange_rel]; exact (RingHom.map_det _ _).symm.trans (congrArg _ (TauCeti.QuadraticPresentation.det_quotientSpanSingleton_rel _))
    obtain ⟨h11, h12, h22, hsum⟩ := placeLattice_split_eqs F H (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v D')) (Finset.subset_insert v D') (Finset.disjoint_singleton_left.mpr hv) (by simp)
    let i := (placeLatticeIncl F H (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v D'))).baseChange R; let p₁ := (placeLatticeProj F H {v} (insert v D')).baseChange R
    let q := (placeLatticeProj F H D' (insert v D')).baseChange R; let j₂ := (placeLatticeIncl F H (Finset.subset_insert v D')).baseChange R
    have hi : Function.Injective i := Function.HasLeftInverse.injective ⟨p₁, fun x ↦ by rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h11, LinearMap.baseChange_id, LinearMap.id_apply]⟩
    have hq_surj : Function.Surjective q := Function.HasRightInverse.surjective ⟨j₂, fun y ↦ by rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h22, LinearMap.baseChange_id, LinearMap.id_apply]⟩
    have hex : Function.Exact i q := fun x ↦ ⟨fun hx ↦ ⟨p₁ x, by have hs := congrArg (fun f : _ →ₗ[R] _ ↦ f x) (by rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add, hsum, LinearMap.baseChange_id] : i.comp p₁ + j₂.comp q = LinearMap.id); simpa [hx] using hs⟩,
      fun ⟨y, hy⟩ ↦ by rw [← hy, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h12, LinearMap.baseChange_zero, LinearMap.zero_apply]⟩
    obtain ⟨P, _, hdet⟩ := Pv.exists_extension PD hi hex hq_surj; exact ⟨P, by rw [hdet, hdetv, hdetD, Finset.prod_insert hv]⟩

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
private lemma selmerDepletionMap_placeLatticeToSelmer {S₀ S : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))) :
    (selmerRep F H S₀ T).asModuleEquiv (selmerDepletionMap F H hS T (placeLatticeToSelmer F H S T ((Representation.ofMulAction ℤ _ _).asModuleEquiv.symm (MonoidAlgebra.single (Sum.inr w) 1)))) = QuotientAddGroup.mk (mkDivisorFunctional F H T (Pi.single w.1 1)) := by
  simp only [selmerDepletionMap, placeLatticeToSelmer, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  change QuotientAddGroup.map _ _ (AddMonoidHom.id _) _ (Finsupp.linearCombination ℤ _ (Finsupp.single (Sum.inr w) 1)) = _; rw [Finsupp.linearCombination_single, one_zsmul]; rfl

/-- **Dasgupta–Kakde Lemma 4.3 (depletion shift, `bs-refs/dk.txt` L1552–1610):** -/
theorem quadraticallyPresented_selmer_depletionShift
    {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S) (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (hunram : ∀ v ∈ S \ S₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (A R : Type*) [CommRing A]
    [Module.Flat ℤ A] (h2 : IsUnit (2 : A)) [CommRing R]
    [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R] [Algebra (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    [Module.Flat (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    (hqp : QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S₀ T)) :
    QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) ∧
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) 0 =
        TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S₀ T) 0 *
          Ideal.span {∏ v ∈ S \ S₀, algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (frobEulerFactor F H v)} := by
  let R₀ := minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H); let D := S \ S₀
  let ι₀ := (placeLatticeToSelmer F H S T).comp (placeLatticeIncl F H (Finset.sdiff_subset (s := S) (t := S₀))); let π₀ := selmerDepletionMap F H hS T
  obtain ⟨hDD, _, _, hsum⟩ := placeLattice_split_eqs F H (Finset.sdiff_subset (s := S) (t := S₀)) hS Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hS)
  have hπD : π₀.comp ι₀ = 0 := placeLattice_ext F H _ _ fun w ↦ by
    rcases w with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    rw [LinearMap.comp_apply, LinearMap.comp_apply, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr, LinearMap.zero_apply]
    apply (selmerRep F H S₀ T).asModuleEquiv.injective; rw [map_zero, selmerDepletionMap_placeLatticeToSelmer F H hS T, QuotientAddGroup.eq_zero_iff]
    refine ⟨Pi.single w.1 1, fun p hp ↦ Pi.single_eq_of_ne' (fun heq ↦ ?_) 1, rfl⟩
    subst heq; have hws := Finset.mem_sdiff.mp ((mem_primesAbove_iff F H _).mp w.2)
    rcases hp with hp | ⟨v', hv', hlo'⟩
    · rw [Modulus.mem_support_iff] at hp
      have hex : ∀ U : Finset (HeightOneSpectrum (𝓞 F)), ∏ v' ∈ U, rayIdeal F H v' ≤ w.1.asIdeal → ∃ v' ∈ U, rayIdeal F H v' ≤ w.1.asIdeal := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => intro hle; exact False.elim (w.1.isPrime.ne_top (top_le_iff.mp (by simpa [Ideal.one_eq_top] using hle)))
        | @insert v₀ T₀ hv₀ ih =>
          intro hle; rw [Finset.prod_insert hv₀] at hle
          by_cases h1 : rayIdeal F H v₀ ≤ w.1.asIdeal; · exact ⟨v₀, Finset.mem_insert_self _ _, h1⟩
          by_cases h2 : ∏ v' ∈ T₀, rayIdeal F H v' ≤ w.1.asIdeal; · obtain ⟨v', hv', hv'le⟩ := ih h2; exact ⟨v', Finset.mem_insert_of_mem hv', hv'le⟩
          obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp h1; obtain ⟨b, hb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp h2; exact False.elim ((w.1.isPrime.mem_or_mem (hle (Ideal.mul_mem_mul ha hb))).elim haP hbP)
      obtain ⟨v', hv'T, hdv⟩ := hex T (Ideal.dvd_iff_le.mp hp)
      have hv_eq : v'.asIdeal = (w.1.under (𝓞 F)).asIdeal := (v'.isPrime.isMaximal v'.ne_bot).eq_of_le (w.1.under (𝓞 F)).isPrime.ne_top (Ideal.map_le_iff_le_comap.mp hdv)
      exact Finset.disjoint_left.mp hST (Finset.sdiff_subset ((mem_primesAbove_iff F H _).mp w.2)) (HeightOneSpectrum.ext hv_eq ▸ hv'T)
    · exact hws.2 ((HeightOneSpectrum.ext (show (w.1.under (𝓞 F)).asIdeal = v'.asIdeal from hlo'.over.symm)) ▸ hv')
  have hπS₀ : π₀.comp ((placeLatticeToSelmer F H S T).comp (placeLatticeIncl F H hS)) = placeLatticeToSelmer F H S₀ T := placeLattice_ext F H _ _ fun w ↦ by
    rcases w with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
    rw [LinearMap.comp_apply, LinearMap.comp_apply, placeLatticeIncl, placeLatticeAddMap_single, Sum.elim_inr]
    apply (selmerRep F H S₀ T).asModuleEquiv.injective; rw [selmerDepletionMap_placeLatticeToSelmer F H hS T]
    simp only [placeLatticeToSelmer, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    erw [Finsupp.linearCombination_single, one_zsmul]
  have hray : (selmerToRayDualT F H S₀ T hT_cond1).comp π₀ = selmerToRayDualT F H S T hT_cond1 := by
    ext x; obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective ((selmerRep F H S T).asModuleEquiv x)
    change selmerToRayDualAddT F H S₀ T hT_cond1 (QuotientAddGroup.map _ _ (AddMonoidHom.id _) (divisorFunctionals_anti_left F H hS T) ((selmerRep F H S T).asModuleEquiv x)) = selmerToRayDualAddT F H S T hT_cond1 ((selmerRep F H S T).asModuleEquiv x); rw [← hφ]; rfl
  have hinj_R₀ : Function.Injective (ι₀.baseChange R₀) := by rw [LinearMap.baseChange_comp]; exact (placeLatticeToSelmer_baseChange_injective F H S T hST hT_cond1 A h2).comp (Function.HasLeftInverse.injective ⟨(placeLatticeProj F H D S).baseChange R₀, fun x ↦ by rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hDD, LinearMap.baseChange_id, LinearMap.id_apply]⟩)
  have hex_R₀ : Function.Exact (ι₀.baseChange R₀) (π₀.baseChange R₀) := fun x ↦ ⟨fun hx ↦ by
    have hx' : (selmerToRayDualT F H S T hT_cond1).baseChange R₀ x = 0 := by rw [← hray, LinearMap.baseChange_comp, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨y, rfl⟩ := (exact_placeLatticeToSelmer_selmerToRayDualT F H S T hST hT_cond1 A h2 x).mp hx'
    have hs := congrArg (fun f : _ →ₗ[R₀] _ ↦ f y) (by rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add, hsum, LinearMap.baseChange_id] : (placeLatticeIncl F H (Finset.sdiff_subset (s := S) (t := S₀))).baseChange R₀ ∘ₗ (placeLatticeProj F H D S).baseChange R₀ + (placeLatticeIncl F H hS).baseChange R₀ ∘ₗ (placeLatticeProj F H S₀ S).baseChange R₀ = LinearMap.id)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hs
    have hy0 : (placeLatticeToSelmer F H S₀ T).baseChange R₀ ((placeLatticeProj F H S₀ S).baseChange R₀ y) = 0 := by
      rw [← hπS₀, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply]; nth_rw 1 [← hs] at hx
      rw [map_add, map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.comp_assoc, show π₀ ∘ₗ ι₀ = 0 from hπD, LinearMap.baseChange_zero, LinearMap.zero_apply, zero_add] at hx; exact hx
    have hp0 := (placeLatticeToSelmer_baseChange_injective F H S₀ T (Finset.disjoint_of_subset_left hS hST) hT_cond1 A h2) (hy0.trans (map_zero _).symm)
    refine ⟨(placeLatticeProj F H D S).baseChange R₀ y, ?_⟩; rw [LinearMap.baseChange_comp, LinearMap.comp_apply]; conv_rhs => rw [← hs, hp0, map_zero, add_zero],
    fun ⟨y, hy⟩ ↦ by rw [← hy, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπD, LinearMap.baseChange_zero, LinearMap.zero_apply]⟩
  have hsurj_R₀ := LinearMap.lTensor_surjective R₀ (selmerDepletionMap_surjective F H hS T)
  have hcancel : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) M] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] (f : M →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] N) (t : R ⊗[R₀] (R₀ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M)),
      TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₀ R R N (((f.baseChange R₀).lTensor R) t) = f.baseChange R (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₀ R R M t) := fun f t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul _ u => induction u using TensorProduct.inductionOn with | tmul _ _ => rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul] | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  let eD := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₀ R R (placeLatticeModule F H ∅ D)
  let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₀ R R (SelmerModule F H S T)
  let eS₀ := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₀ R R (SelmerModule F H S₀ T)
  have hinj_R : Function.Injective (ι₀.baseChange R) := fun x y hxy ↦ by apply eD.symm.injective; apply Module.Flat.lTensor_preserves_injective_linearMap _ hinj_R₀; apply eS.injective; rw [hcancel ι₀, hcancel ι₀, eD.apply_symm_apply, eD.apply_symm_apply, hxy]
  have hex_R : Function.Exact (ι₀.baseChange R) (π₀.baseChange R) := fun x ↦ by
    rw [show π₀.baseChange R x = 0 ↔ (π₀.baseChange R₀).lTensor R (eS.symm x) = 0 by rw [← eS₀.map_eq_zero_iff, hcancel π₀, eS.apply_symm_apply], lTensor_exact R hex_R₀ hsurj_R₀ (eS.symm x)]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eD y, by rw [← hcancel ι₀, hy, eS.apply_symm_apply]⟩, fun ⟨y, hy⟩ ↦ ⟨eD.symm y, eS.injective (by rw [hcancel ι₀, eD.apply_symm_apply, hy, eS.apply_symm_apply])⟩⟩
  obtain ⟨PD, hdetD⟩ := placeLattice_baseChange_qp F H R D hunram; obtain ⟨m₀, hm₀, M₀, ⟨e₀⟩⟩ := TauCeti.isQuadraticallyPresented_iff_exists_linearEquiv.mp hqp
  let P₀ := (TauCeti.QuadraticPresentation.cokernel hm₀ M₀).map e₀; obtain ⟨P, _, hdetP⟩ := PD.exists_extension P₀ hinj_R hex_R (LinearMap.lTensor_surjective R (selmerDepletionMap_surjective F H hS T))
  have _ := P.finite; have _ := P₀.finite; exact ⟨P.isQuadraticallyPresented, by rw [P.fittingIdeal_eq, P₀.fittingIdeal_eq, hdetP, hdetD, Ideal.span_singleton_mul_span_singleton, mul_comm]⟩

private lemma tensor_placeLattice_nontrivial_of_trivialZero
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Type*) [Field K] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K]
    (ψ : (H ≃ₐ[F] H) →* Kˣ) (hψ_alg : ∀ g, algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K (MonoidAlgebra.of ℤ _ g) = (ψ g : K))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) (w : HeightOneSpectrum (𝓞 H)) (hlo : w.asIdeal.LiesOver v.asIdeal) (hker : decompSubgroup F H w ≤ ψ.ker) :
    Nontrivial (K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ S) := by
  let G := H ≃ₐ[F] H; let eY := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ S)).asModuleEquiv
  let w' : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _)) := ⟨w, (mem_primesAbove_iff F H _).mpr ((HeightOneSpectrum.ext (show (w.under (𝓞 F)).asIdeal = v.asIdeal from hlo.over.symm)).symm ▸ hv)⟩
  let w₀ : PlacesAbove F H ∅ S := Sum.inr w'; let χ_p : PlacesAbove F H ∅ S → K := fun p ↦ if h : ∃ σ : G, σ • w₀ = p then (ψ h.choose : K) else 0
  have hstab : ∀ {σ₁ σ₂ : G}, σ₁ • w₀ = σ₂ • w₀ → ψ σ₁ = ψ σ₂ := fun {σ₁ σ₂} heq ↦ by
    have hact : actPlace (σ₂⁻¹ * σ₁) w = w := by rw [← val_smul_primesAbove F H S (σ₂⁻¹ * σ₁) w']; exact congrArg Subtype.val (Sum.inr.inj (show (σ₂⁻¹ * σ₁) • w₀ = w₀ by rw [mul_smul, heq, inv_smul_smul]))
    have hmem := hker hact; rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem; exact hmem.symm
  have hχ_smul : ∀ τ p, χ_p (τ • p) = (ψ τ : K) * χ_p p := fun τ p ↦ by
    dsimp only [χ_p]; by_cases h₁ : ∃ σ : G, σ • w₀ = τ • p <;> by_cases h₂ : ∃ σ : G, σ • w₀ = p <;> simp only [h₁, h₂, ↓reduceDIte, mul_zero]
    · rw [hstab (h₁.choose_spec.trans (by rw [← h₂.choose_spec, mul_smul])), map_mul, Units.val_mul]
    · obtain ⟨σ, hσ⟩ := h₁; exact False.elim (h₂ ⟨τ⁻¹ * σ, by rw [mul_smul, hσ, inv_smul_smul]⟩)
    · obtain ⟨σ, hσ⟩ := h₂; exact False.elim (h₁ ⟨τ * σ, by rw [mul_smul, hσ]⟩)
  have hχ_w₀ : χ_p w₀ = 1 := by have h1 : ∃ σ : G, σ • w₀ = w₀ := ⟨1, one_smul _ _⟩; simp only [χ_p, dite_eq_left h1]; rw [hstab (h1.choose_spec.trans (one_smul G w₀).symm), map_one, Units.val_one]
  let fRaw := (Finsupp.linearCombination ℤ χ_p).toAddMonoidHom.comp (MonoidAlgebra.coeffAddEquiv : MonoidAlgebra ℤ _ ≃+ (_ →₀ ℤ)).toAddMonoidHom
  have hfS : ∀ p k, fRaw (MonoidAlgebra.single p k) = k • χ_p p := fun p k ↦ by change Finsupp.linearCombination ℤ χ_p (Finsupp.single p k) = _; rw [Finsupp.linearCombination_single]
  let fLin : placeLatticeModule F H ∅ S →ₗ[MonoidAlgebra ℤ G] K :=
    { toFun := fun y ↦ fRaw (eY y), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun r y ↦ by
        revert y; induction r using MonoidAlgebra.induction_on with
        | of g => intro y; rw [RingHom.id_apply, Algebra.smul_def, hψ_alg g, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]; induction eY y using MonoidAlgebra.induction_linear with | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add] | single p _ => rw [Representation.ofMulAction_single, hfS, hfS, hχ_smul, zsmul_eq_mul, zsmul_eq_mul]; ring
        | add _ _ ha hb => intro y; simp only [RingHom.id_apply, add_smul, map_add] at ha hb ⊢; rw [ha y, hb y]
        | smul _ _ ha => intro y; simp only [RingHom.id_apply, smul_assoc] at ha ⊢; rw [map_zsmul, map_zsmul, ha y] }
  let F_lin := TensorProduct.lift ((LinearMap.mul (MonoidAlgebra ℤ G) K).compl₂ fLin)
  have hF1 : F_lin ((1 : K) ⊗ₜ[MonoidAlgebra ℤ G] eY.symm (MonoidAlgebra.single w₀ 1)) = 1 := by rw [TensorProduct.lift.tmul]; change (1 : K) * fRaw (eY (eY.symm (MonoidAlgebra.single w₀ 1))) = 1; rw [one_mul, eY.apply_symm_apply, hfS, one_zsmul, hχ_w₀]
  exact ⟨⟨(1 : K) ⊗ₜ[MonoidAlgebra ℤ G] eY.symm (MonoidAlgebra.single w₀ 1), 0, fun h0 ↦ by have h1 := congrArg F_lin h0; rw [hF1, map_zero] at h1; exact one_ne_zero h1⟩⟩

private lemma lTensor_injective_of_minusChar {G : Type*} [CommGroup G] [Finite G] (c : G) (K : Type*) [Field K] [CharZero K] (ψ : G →* Kˣ) [Algebra (minusGroupRing K G c) K]
    (hβ_single : ∀ (g : G) (a : K), algebraMap (minusGroupRing K G c) K (Ideal.Quotient.mk _ (MonoidAlgebra.single g a)) = a * (ψ g : K))
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (minusGroupRing K G c) M] [Module (minusGroupRing K G c) N] (f : M →ₗ[minusGroupRing K G c] N) (hf : Function.Injective f) : Function.Injective (f.lTensor K) := by
  classical
  let R_K := minusGroupRing K G c; let _ : Fintype G := Fintype.ofFinite G; let invCard : K := (Nat.card G : K)⁻¹
  let e_ψ : R_K := Ideal.Quotient.mk _ (invCard • ∑ σ : G, ((ψ σ⁻¹ : Kˣ) : K) • MonoidAlgebra.single σ (1 : K))
  have hβ_e : algebraMap R_K K e_ψ = 1 := by
    change algebraMap R_K K (Ideal.Quotient.mk _ _) = 1; simp only [Finset.smul_sum, map_sum]
    have hsum : ∑ σ : G, algebraMap R_K K (Ideal.Quotient.mk _ (invCard • (((ψ σ⁻¹ : Kˣ) : K) • MonoidAlgebra.single σ (1 : K)))) = ∑ _ : G, invCard := Finset.sum_congr rfl fun σ _ ↦ by rw [smul_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, hβ_single, mul_assoc, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have hsmul_mk : ∀ (c₀ : K) (z : MonoidAlgebra K G), Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single (1 : G) (1 : K) + MonoidAlgebra.single c 1}) (c₀ • z) = c₀ • Ideal.Quotient.mk _ z := fun _ _ ↦ rfl
  have hKRK : ∀ a : K, algebraMap R_K K (algebraMap K R_K a) = a := fun a ↦ by change algebraMap R_K K (Ideal.Quotient.mk _ (MonoidAlgebra.single 1 a)) = a; rw [hβ_single, map_one, Units.val_one, mul_one]
  have hr_e : ∀ r : R_K, r * e_ψ = (algebraMap R_K K r) • e_ψ := fun r ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r; induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, hβ_single, one_mul]; change Ideal.Quotient.mk _ (MonoidAlgebra.single g 1 * (invCard • ∑ σ : G, _)) = (ψ g : K) • e_ψ; rw [Algebra.mul_smul_comm, Finset.mul_sum]
      have hreidx : ∑ σ : G, MonoidAlgebra.single g (1 : K) * (((ψ σ⁻¹ : Kˣ) : K) • MonoidAlgebra.single σ (1 : K)) = (ψ g : K) • ∑ τ : G, ((ψ τ⁻¹ : Kˣ) : K) • MonoidAlgebra.single τ (1 : K) := by
        rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ ↦ ?_; rw [Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, Equiv.coe_mulLeft, smul_smul, mul_inv_rev, map_mul, Units.val_mul]; congr 1; rw [mul_left_comm (ψ g : K), ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
      rw [hreidx, smul_comm, hsmul_mk]
    | add _ _ h₁ h₂ => rw [map_add, add_mul, h₁, h₂, map_add, add_smul]
    | smul a y' ha => rw [hsmul_mk]; change (a • Ideal.Quotient.mk _ y') * e_ψ = (algebraMap R_K K (a • Ideal.Quotient.mk _ y')) • e_ψ; rw [smul_mul_assoc, ha, smul_smul]; congr 1; rw [Algebra.smul_def, map_mul, hKRK]
  let s : K →ₗ[R_K] R_K := { toFun := fun a ↦ a • e_ψ, map_add' := fun _ _ ↦ add_smul _ _ e_ψ, map_smul' := fun r a ↦ by rw [RingHom.id_apply, Algebra.smul_def r a, mul_comm, mul_smul, ← hr_e, Algebra.smul_def a, Algebra.smul_def a, mul_left_comm, smul_eq_mul] }
  have hcomp : (Algebra.linearMap R_K K).comp s = LinearMap.id := by ext a; change algebraMap R_K K (a • e_ψ) = a; rw [Algebra.smul_def, map_mul, hβ_e, mul_one, hKRK]
  have hs_inj : Function.Injective (s.rTensor M) := Function.HasLeftInverse.injective ⟨(Algebra.linearMap R_K K).rTensor M, fun x ↦ by rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, LinearMap.rTensor_id, LinearMap.id_apply]⟩
  intro x y hxy; apply hs_inj; apply (TensorProduct.lid R_K M).injective; apply hf
  have hsq : ∀ t : K ⊗[R_K] M, TensorProduct.lid R_K N (f.lTensor R_K (s.rTensor M t)) = f (TensorProduct.lid R_K M (s.rTensor M t)) := fun t ↦ by induction t using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hsq2 : ∀ t : K ⊗[R_K] M, s.rTensor N (f.lTensor K t) = f.lTensor R_K (s.rTensor M t) := fun t ↦ by induction t using TensorProduct.inductionOn with | tmul _ _ => rfl | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [← hsq x, ← hsq y, ← hsq2 x, ← hsq2 y, hxy]

private lemma finrank_selmer_pos_of_trivialZero_field (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (K : Type*) [Field K] [CharZero K] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K] (ψ : (H ≃ₐ[F] H) →* Kˣ) (hψ_odd : ψ (cmConjAut F H) = -1)
    (hψ_alg : ∀ g, algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K (MonoidAlgebra.of ℤ _ g) = (ψ g : K))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) (w : HeightOneSpectrum (𝓞 H)) (hlo : w.asIdeal.LiesOver v.asIdeal) (hker : decompSubgroup F H w ≤ ψ.ker) :
    0 < Module.finrank K (K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) := by
  let G := H ≃ₐ[F] H; let R_K := minusGroupRing K G (cmConjAut F H)
  let β : R_K →+* K := Ideal.Quotient.lift _ (MonoidAlgebra.liftNCRingHom (RingHom.id K) ((Units.coeHom K).comp ψ) fun _ _ ↦ Commute.all _ _) fun x hx ↦ by obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx; simp [show (ψ (cmConjAut F H) : K) = -1 by rw [hψ_odd]; simp]
  let _ : Algebra R_K K := β.toAlgebra
  have hβ_single : ∀ (g : G) (a : K), algebraMap R_K K (Ideal.Quotient.mk _ (MonoidAlgebra.single g a)) = a * (ψ g : K) := fun g a ↦ by change MonoidAlgebra.liftNC (RingHom.id K : K →+ K) ((Units.coeHom K).comp ψ) (MonoidAlgebra.single g a) = _; rw [MonoidAlgebra.liftNC_single]; rfl
  have hstRK : IsScalarTower (MonoidAlgebra ℤ G) R_K K := IsScalarTower.of_algebraMap_eq fun z ↦ by
    induction z using MonoidAlgebra.induction_on with | of g => rw [hψ_alg g]; change (ψ g : K) = algebraMap R_K K (Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom G (algebraMap ℤ K) (MonoidAlgebra.single g 1))); rw [MonoidAlgebra.mapRingHom_single, map_one, hβ_single, one_mul] | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂] | smul _ _ ha => simp only [map_zsmul, ha]
  have : Module.Flat ℤ K := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr <| by
    rw [eq_bot_iff]; rintro x ⟨⟨n, hn⟩, hnx⟩
    change n • x = 0 at hnx
    rw [zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at hnx
    exact hnx.resolve_left (nonZeroDivisors.ne_zero hn)
  have hinj_RK : Function.Injective ((placeLatticeToSelmer F H S T).baseChange R_K) := by simpa [R_K, G] using placeLatticeToSelmer_baseChange_injective F H S T hST hT_cond1 K (Ne.isUnit (by norm_num))
  have hinj_K_RK := lTensor_injective_of_minusChar (cmConjAut F H) K ψ hβ_single _ hinj_RK
  have hinj_K : Function.Injective ((placeLatticeToSelmer F H S T).baseChange K) := by
    let eY := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R_K K K (placeLatticeModule F H ∅ S); let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R_K K K (SelmerModule F H S T)
    intro x y hxy; apply eY.symm.injective; apply hinj_K_RK; apply eS.injective
    have hcomm : ∀ t : K ⊗[R_K] (R_K ⊗[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ S), eS (((placeLatticeToSelmer F H S T).baseChange R_K).lTensor K t) = (placeLatticeToSelmer F H S T).baseChange K (eY t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ u => induction u using TensorProduct.inductionOn with | tmul _ _ => dsimp only [eS, eY]; rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul] | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hcomm, hcomm, eY.apply_symm_apply, eY.apply_symm_apply, hxy]
  have _ := tensor_placeLattice_nontrivial_of_trivialZero S K ψ hψ_alg v hv w hlo hker; have _ := Function.Injective.nontrivial hinj_K; exact Module.finrank_pos

/-- **Dasgupta–Kakde Lemma 3.2 (single character, `bs-refs/dk.txt` L953–975):** -/
theorem fittingIdeal_selmer_eq_bot_of_trivialZero_char
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (O : Type*) [CommRing O] [IsDomain O] [CharZero O] (ψ : (H ≃ₐ[F] H) →* Oˣ) (hψ_odd : ψ (cmConjAut F H) = -1)
    (hzero : ∃ v ∈ S, ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal ∧ decompSubgroup F H w ≤ ψ.ker) :
    letI : Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) O := ((ψ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap ℤ O))).toAlgebra
    TauCeti.fittingIdeal O (O ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) 0 = ⊥ := by
  let G := H ≃ₐ[F] H; let _ : Algebra (MonoidAlgebra ℤ G) O := ((ψ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G (algebraMap ℤ O))).toAlgebra
  let K := FractionRing O; let ψ_K : G →* Kˣ := (Units.map (algebraMap O K).toMonoidHom).comp ψ
  have hψK_alg : ∀ g : G, algebraMap (MonoidAlgebra ℤ G) K (MonoidAlgebra.of ℤ G g) = (ψ_K g : K) := fun g ↦ by rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) O K]; change algebraMap O K (ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (MonoidAlgebra.single g 1))) = _; rw [MonoidAlgebra.mapRingHom_single, map_one]; simp [MonoidHom.charEval, ψ_K]
  rw [← Ideal.map_eq_bot_iff_of_injective (IsFractionRing.injective O K), TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank, (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) O K K _).finrank_eq]
  obtain ⟨v, hv, w, hlo, hker⟩ := hzero; exact finrank_selmer_pos_of_trivialZero_field F H S T hST hT_cond1 K ψ_K (Units.ext (by simp [ψ_K, hψ_odd])) hψK_alg v hv w hlo fun σ hσ ↦ by rw [MonoidHom.mem_ker]; simp [ψ_K, MonoidHom.mem_ker.mp (hker hσ)]

/-- **Dasgupta–Kakde Lemma 3.2 (`bs-refs/dk.txt` L976–988):** -/
theorem fittingIdeal_selmer_eq_bot_of_trivialZero
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (O : Type*) [CommRing O] [IsDomain O] [CharZero O] (Ψ : Set ((H ≃ₐ[F] H) →* Oˣ)) (hΨ_odd : ∀ ψ ∈ Ψ, ψ (cmConjAut F H) = -1)
    (hzero : ∀ ψ ∈ Ψ, ∃ v ∈ S, ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal ∧ decompSubgroup F H w ≤ ψ.ker) :
    letI : Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Ψ.charGroupRing := (((Set.charGroupRing.proj Ψ).toRingHom).comp (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap ℤ O))).toAlgebra
    TauCeti.fittingIdeal Ψ.charGroupRing (Ψ.charGroupRing ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) 0 = ⊥ := by
  let G := H ≃ₐ[F] H; let _ : Algebra (MonoidAlgebra ℤ G) Ψ.charGroupRing := (((Set.charGroupRing.proj Ψ).toRingHom).comp (MonoidAlgebra.mapRingHom G (algebraMap ℤ O))).toAlgebra
  rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]; apply Set.charGroupRing.ext; rintro ⟨ψ, hψ⟩
  let _ : Algebra (MonoidAlgebra ℤ G) O := ((ψ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G (algebraMap ℤ O))).toAlgebra
  let ev : Ψ.charGroupRing →ₐ[O] O := Set.charGroupRing.evalAlgHom hψ; let _ : Algebra Ψ.charGroupRing O := ev.toRingHom.toAlgebra
  have hst : IsScalarTower (MonoidAlgebra ℤ G) Ψ.charGroupRing O := IsScalarTower.of_algebraMap_eq fun z ↦ by change ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z) = ev ((Set.charGroupRing.proj Ψ) (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z)); rw [← AlgHom.comp_apply, Set.charGroupRing.evalAlgHom_comp_proj]
  have hmap : (TauCeti.fittingIdeal Ψ.charGroupRing (Ψ.charGroupRing ⊗[MonoidAlgebra ℤ G] SelmerModule F H S T) 0).map (algebraMap Ψ.charGroupRing O) = ⊥ := by
    rw [← TauCeti.fittingIdeal_baseChange _ O 0, TauCeti.fittingIdeal_congr (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) Ψ.charGroupRing O O (SelmerModule F H S T)) 0]; exact fittingIdeal_selmer_eq_bot_of_trivialZero_char F H S T hST hT_cond1 O ψ (hΨ_odd ψ hψ) (hzero ψ hψ)
  have hevx : ev x ∈ (⊥ : Ideal O) := hmap ▸ Ideal.mem_map_of_mem (algebraMap Ψ.charGroupRing O) hx; rwa [Ideal.mem_bot, Set.charGroupRing.evalAlgHom_apply] at hevx

end Lemma43And32

end Lib.BrumerStark
