module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.TiltingFieldHelpers
import Lib.General.Groups.RationalGL2.BorelFiniteGen
import Lib.General.Groups.RationalGL2.CohomologyBaseChange
import Lib.General.Groups.RationalGL2.ExtCohomology
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.KempfVanishing
import Lib.General.Groups.RationalGL2.LerayDegeneration
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.Field.ZMod

/-!
# BS2 Lemma 7.8: Borel cohomology vanishing and the natural mod-2 surjection `s_{V, j}`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section Lemma78

private noncomputable def twistBModuleIso {R : Type u} [CommRing R] {V₁ V₂ : GL2Mod R}
    (e : V₁ ≅ V₂) (j : ℤ) : twistBModule R V₁ j ≅ twistBModule R V₂ j where
  hom := twistBModuleMap R e.hom j
  inv := twistBModuleMap R e.inv j
  hom_inv_id := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun v s ↦
    congrArg (· ⊗ₜ[R] s)
      (congrFun (congrArg (fun g : V₁ ⟶ V₁ ↦ (g : V₁ → V₁)) e.hom_inv_id) v))
  inv_hom_id := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun v s ↦
    congrArg (· ⊗ₜ[R] s)
      (congrFun (congrArg (fun g : V₂ ⟶ V₂ ↦ (g : V₂ → V₂)) e.inv_hom_id) v))

private lemma borelCohomology_subsingleton_of_iso {k : Type u} [CommRing k] {M N : BMod k}
    (e : M ≅ N) (i : ℕ) (hN : Subsingleton (borelCohomology k N i)) :
    Subsingleton (borelCohomology k M i) := by
  let iso : borelCohomology k M i ≅ borelCohomology k N i := (borelCohomologyFunctor k i).mapIso e
  exact @Equiv.subsingleton _ _ iso.toLinearEquiv.toEquiv hN

private lemma twistBModule_isZero {R : Type u} [CommRing R] {V : GL2Mod R}
    (hV : Limits.IsZero V) (j : ℤ) : Limits.IsZero (twistBModule R V j) := by
  rw [Limits.IsZero.iff_id_eq_zero] at hV ⊢
  refine TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun v s ↦ ?_)
  change (((𝟙 V : V ⟶ V) (v : V) : V) : (resB R).obj V) ⊗ₜ[R] s = 0
  rw [hV]; exact TensorProduct.zero_tmul _ _

private lemma borelCohomology_twist_subsingleton_of_hasGoodFiltration {k : Type u} [Field k]
    {V : GL2Mod k} (hV : HasGoodFiltration k V) {j : ℤ} {i : ℕ}
    (hnabla : ∀ (a b : ℤ), a ≤ b →
      Subsingleton (borelCohomology k (twistBModule k (nablaWeight k a b) j) i)) :
    Subsingleton (borelCohomology k (twistBModule k V j) i) := by
  induction hV with
  | @zero V h =>
    have hid := (Limits.IsZero.iff_id_eq_zero (borelCohomology k (twistBModule k V j) i)).1
      ((borelCohomologyFunctor k i).map_isZero (twistBModule_isZero h j))
    exact ⟨fun x y ↦
      (by simpa using LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hid) x : x = 0).trans
        (by simpa using LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hid) y : y = 0).symm⟩
  | nabla a b hab e => exact borelCohomology_subsingleton_of_iso (twistBModuleIso e j) i (hnabla a b hab)
  | @ext _ S hS _ _ e ih₁ ih₃ =>
    have hfg : twistBModuleMap k S.f j ≫ twistBModuleMap k S.g j = 0 :=
      TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun v s ↦ by
        have h0 : S.g (S.f (v : S.X₁)) = 0 :=
          congrFun (congrArg (fun h : S.X₁ ⟶ S.X₃ ↦ (h : S.X₁ → S.X₃)) S.zero) v
        change ((S.g (S.f (v : S.X₁)) : S.X₃) : (resB k).obj S.X₃) ⊗ₜ[k] s = 0
        rw [h0, TensorProduct.zero_tmul])
    let SC := ShortComplex.mk (twistBModuleMap k S.f j) (twistBModuleMap k S.g j) hfg
    have hS' : SC.ShortExact := TauCeti.ComoduleCat.shortComplex_shortExact SC
      (rTensor_exact (charModule k j (-j))
        (S.comoduleCat_exact_iff_function_exact.1 hS.exact) hS.comoduleCat_surjective_g)
      (Module.Flat.rTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f)
      (LinearMap.rTensor_surjective (charModule k j (-j)) hS.comoduleCat_surjective_g)
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (TauCeti.Comodule.Cohomology.mapShortComplex₂_exact (R := k) (H := OB k) hS' i)
    refine borelCohomology_subsingleton_of_iso (twistBModuleIso e j) i ⟨fun x y ↦ ?_⟩
    suffices hz : ∀ z : borelCohomology k (twistBModule k S.X₂ j) i, z = 0 from (hz x).trans (hz y).symm
    intro z
    obtain ⟨w, hw⟩ := (hex z).1 (@Subsingleton.elim _ ih₃ _ 0)
    have hw0 : w = 0 := @Subsingleton.elim _ ih₁ w 0
    exact hw.symm.trans (by rw [hw0, map_zero]; rfl)

private noncomputable def twistBModuleRid (V : GL2Mod ℤ) (j : ℤ) :
    (twistBModule ℤ V j : Type) ≃ₗ[ℤ] (V : Type) :=
  TensorProduct.rid ℤ V

private lemma twistBModule_flat (V : GL2Mod ℤ) (_ : Module.Flat ℤ V) (j : ℤ) :
    Module.Flat ℤ (twistBModule ℤ V j) :=
  Module.Flat.of_linearEquiv (twistBModuleRid V j)

private lemma twistBModule_finite (V : GL2Mod ℤ) (_ : Module.Finite ℤ V) (j : ℤ) :
    Module.Finite ℤ (twistBModule ℤ V j) :=
  Module.Finite.equiv (twistBModuleRid V j).symm

private lemma twistBModule_directSum {V : GL2Mod ℤ} {ι : Type} [DecidableEq ι]
    (W : ι → GL2Mod ℤ) (incl : ∀ α, W α ⟶ V)
    (hinj : ∀ α, Function.Injective (toGL2LinearMap ℤ (incl α)))
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl α)))) (j : ℤ) :
    (∀ α, Function.Injective (toBLinearMap ℤ (twistBModuleMap ℤ (incl α) j))) ∧
      DirectSum.IsInternal (fun α ↦ LinearMap.range (toBLinearMap ℤ (twistBModuleMap ℤ (incl α) j))) := by
  let eV := twistBModuleRid V j
  have hcomm (α : ι) : toBLinearMap ℤ (twistBModuleMap ℤ (incl α) j) =
      eV.symm.toLinearMap ∘ₗ toGL2LinearMap ℤ (incl α) ∘ₗ (twistBModuleRid (W α) j).toLinearMap := by
    refine TensorProduct.ext' fun w (z : ℤ) ↦ ?_
    let w' : W α := w
    have hsm : (incl α) ((z : ℤ) • w') = (z : ℤ) • incl α w' := map_smul (incl α) z w'
    change ((incl α w' : V) : (resB ℤ).obj V) ⊗ₜ[ℤ] (z : charModule ℤ j (-j)) =
      ((incl α ((z : ℤ) • w') : V) : (resB ℤ).obj V) ⊗ₜ[ℤ] ((1 : ℤ) : charModule ℤ j (-j))
    erw [hsm]
    have h3 : ((z : ℤ) • (incl α w' : (resB ℤ).obj V)) ⊗ₜ[ℤ] ((1 : ℤ) : charModule ℤ j (-j)) =
        ((incl α w' : (resB ℤ).obj V)) ⊗ₜ[ℤ] (z : charModule ℤ j (-j)) :=
      (TensorProduct.smul_tmul (R := ℤ) z _ _).trans (by change _ ⊗ₜ[ℤ] (z * 1 : ℤ) = _; rw [mul_one])
    exact h3.symm
  have hinj' (α : ι) : Function.Injective (toBLinearMap ℤ (twistBModuleMap ℤ (incl α) j)) := by
    rw [hcomm α]; exact eV.symm.injective.comp ((hinj α).comp (twistBModuleRid (W α) j).injective)
  have hrange (α : ι) : LinearMap.range (toBLinearMap ℤ (twistBModuleMap ℤ (incl α) j)) =
      Submodule.map eV.symm.toLinearMap (LinearMap.range (toGL2LinearMap ℤ (incl α))) := by
    rw [hcomm α, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (twistBModuleRid (W α) j).surjective, Submodule.map_top]
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hsum
  refine ⟨hinj', (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩⟩
  · simp_rw [hrange]; exact hind.map_orderIso (Submodule.orderIsoMapComap eV.symm)
  · simp_rw [hrange, ← Submodule.map_iSup, htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr eV.symm.surjective]

private lemma borelBaseChangeMap_tmul {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {A B : BMod R} (f : A ⟶ B) (s : S) (x : A) :
    (borelBaseChangeMap S f : S ⊗[R] A → S ⊗[R] B) (s ⊗ₜ[R] x) = s ⊗ₜ[R] f x := by
  unfold borelBaseChange borelBaseChangeMap; erw [TauCeti.ComoduleCat.hom_ofHom]
  simp only [TauCeti.Comodule.corestrictHom_apply, TauCeti.Comodule.Hom.baseChange_tmul]; rfl

private lemma borelBaseChangeMap_comp_eq_id {R : Type u} (S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {M N : BMod R} (f : M ⟶ N) (g : N ⟶ M) (hfg : f ≫ g = 𝟙 M) :
    borelBaseChangeMap S f ≫ borelBaseChangeMap S g = 𝟙 (borelBaseChange S M) := by
  refine TauCeti.ComoduleCat.hom_ext S (OB S) (LinearMap.congr_fun (by
    let _ : Module R (borelBaseChange S M) := Module.compHom (borelBaseChange S M) (algebraMap R S)
    let _ : IsScalarTower R S (borelBaseChange S M) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    exact TensorProduct.AlgebraTensorModule.ext fun s m ↦ by
      change borelBaseChangeMap S g (borelBaseChangeMap S f (s ⊗ₜ[R] m)) = s ⊗ₜ[R] m
      rw [borelBaseChangeMap_tmul, borelBaseChangeMap_tmul, ← TauCeti.ComoduleCat.comp_apply, hfg]; rfl))

private noncomputable def borelBaseChangeIso {R : Type u} (S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {M N : BMod R} (e : M ≅ N) : borelBaseChange S M ≅ borelBaseChange S N where
  hom := borelBaseChangeMap S e.hom
  inv := borelBaseChangeMap S e.inv
  hom_inv_id := borelBaseChangeMap_comp_eq_id S e.hom e.inv e.hom_inv_id
  inv_hom_id := borelBaseChangeMap_comp_eq_id S e.inv e.hom e.inv_hom_id

private lemma borelCohomology_twist_zmod_subsingleton_of_finite (W : GL2Mod ℤ)
    (hflat : Module.Flat ℤ W) (j : ℤ) (i p : ℕ) [Fact p.Prime]
    (hk : Subsingleton (borelCohomology (AlgebraicClosure (ZMod p))
      (twistBModule (AlgebraicClosure (ZMod p))
        (gl2BaseChange (AlgebraicClosure (ZMod p)) W) j) i)) :
    Subsingleton (ZMod p ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ W j) i) := by
  let k := AlgebraicClosure (ZMod p)
  have : Module.Flat ℤ (twistBModule ℤ W j) := twistBModule_flat W hflat j
  obtain ⟨eBC₁⟩ := borelBaseChange_twist_iso (ZMod p) W j
  obtain ⟨eBC₂⟩ := borelBaseChange_twist_iso k (gl2BaseChange (ZMod p) W) j
  let eK : borelBaseChange k (borelBaseChange (ZMod p) (twistBModule ℤ W j)) ≅
      twistBModule k (gl2BaseChange k W) j :=
    (borelBaseChangeIso k eBC₁).trans (eBC₂.trans (twistBModuleIso (gl2BaseChangeTowerIso p W k) j))
  obtain ⟨eFlat⟩ := borelCohomology_flatBaseChange (R := ZMod p) k
    (borelBaseChange (ZMod p) (twistBModule ℤ W j)) i
  have hsub₁ := borelCohomology_subsingleton_of_iso eK i hk
  have hsub₂ : Subsingleton (k ⊗[ZMod p]
      borelCohomology (ZMod p) (borelBaseChange (ZMod p) (twistBModule ℤ W j)) i) :=
    @Function.Injective.subsingleton _ _ _ eFlat.toEquiv.injective hsub₁
  exact @Function.Injective.subsingleton _ _ _
    (borelCohomologyBaseChangeMap_zmod_injective (M := twistBModule ℤ W j) (p := p) (i := i))
    (subsingleton_of_tensor_field (K := k) hsub₂)

private lemma surjective_of_baseChange_field {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A B : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (f : A →ₗ[F] B) (hf : Function.Surjective (f.baseChange K)) : Function.Surjective f := by
  let _ := Module.Free.of_divisionRing F K
  let b := Module.Free.chooseBasis F K
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp
    (fun hz ↦ one_ne_zero (b.repr.injective (hz.trans (map_zero _).symm)))
  let φ : K →ₗ[F] F := (b.repr 1 i)⁻¹ • b.coord i
  have hφ : φ 1 = 1 := by simp [φ, inv_mul_cancel₀ hi]
  intro y; obtain ⟨z, hz⟩ := hf ((1 : K) ⊗ₜ[F] y)
  refine ⟨TensorProduct.lid F A (φ.rTensor A z), ?_⟩
  have hcomm : ∀ u : K ⊗[F] A,
      f (TensorProduct.lid F A (φ.rTensor A u)) = TensorProduct.lid F B (φ.rTensor B (f.baseChange K u)) := by
    intro u; induction u using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul c a => simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.baseChange_tmul, map_smul]
  rw [hcomm z, hz]; simp [hφ]

private lemma isGoodIntModule_of_finite {W : GL2Mod ℤ} (hW : IsGoodFiniteIntModule W) :
    IsGoodIntModule W := by
  refine ⟨hW.1, PUnit, inferInstance, fun _ ↦ W, fun _ ↦ 𝟙 W, fun _ ↦ Function.injective_id, ?_,
    fun _ ↦ hW⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun ⟨⟩ ↦ disjoint_bot_right.mono_right (iSup₂_le fun j hj ↦
    absurd (Subsingleton.elim j PUnit.unit) hj), ?_⟩
  have htop : LinearMap.range (toGL2LinearMap ℤ (𝟙 W)) = ⊤ :=
    LinearMap.range_eq_top.mpr Function.surjective_id
  simp [htop]

private lemma borelCohomology_tmul_decomp {V : GL2Mod ℤ} {ι : Type} [DecidableEq ι]
    (W : ι → GL2Mod ℤ) (incl : ∀ α, W α ⟶ V)
    (hinj : ∀ α, Function.Injective (toGL2LinearMap ℤ (incl α)))
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl α))))
    (j p : ℕ) [Fact p.Prime] (c : ZMod p) (b : borelCohomology ℤ (twistBModule ℤ V (j : ℤ)) j) :
    ∃ (s : Finset ι) (f : ∀ α, borelCohomology ℤ (twistBModule ℤ (W α) (j : ℤ)) j),
      c ⊗ₜ[ℤ] b = ∑ α ∈ s,
        ((borelCohomologyFunctor ℤ j).map (twistBModuleMap ℤ (incl α) (j : ℤ))).hom.baseChange (ZMod p)
          (c ⊗ₜ[ℤ] f α) := by
  classical
  obtain ⟨hinjB, hsumB⟩ := twistBModule_directSum W incl hinj hsum (j : ℤ)
  obtain ⟨eDS, heDS⟩ := cohomology_directSum_equiv (twistBModule ℤ V (j : ℤ))
    (fun α ↦ twistBModule ℤ (W α) (j : ℤ)) (fun α ↦ twistBModuleMap ℤ (incl α) (j : ℤ))
    hinjB hsumB j
  refine ⟨(eDS.symm b).support, fun α ↦ eDS.symm b α, ?_⟩
  have hb : b = ∑ α ∈ (eDS.symm b).support, eDS (DirectSum.of _ α (eDS.symm b α)) := by
    conv_lhs => rw [← eDS.apply_symm_apply b, ← DirectSum.sum_support_of (eDS.symm b), map_sum]
  conv_lhs => rw [hb, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [heDS α (eDS.symm b α)]; rfl

private lemma gl2H0ToBorelTwist_zmod2_surj_of_finite (W : GL2Mod ℤ) (hW : IsGoodFiniteIntModule W)
    {j : ℕ} (hj : 2 ≤ j) (k : Type) [Field k] [Algebra (ZMod 2) k] [IsAlgClosed k] :
    Function.Surjective ((gl2H0ToBorelTwist ℤ W j).baseChange (ZMod 2)) := by
  rcases hW with ⟨hflat, _, halg⟩
  let U := gl2BaseChange (ZMod 2) W
  let eTower := gl2BaseChangeTowerIso 2 W k
  have hsurj_k_alg := gl2H0ToBorelTwist_surjective_of_hasGoodFiltration k (halg k) hj
  have hsurj_k : Function.Surjective (gl2H0ToBorelTwist k (gl2BaseChange k U) j) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj_k_alg (((borelCohomologyFunctor k j).map
      (twistBModuleMap k eTower.hom (j : ℤ))).hom y)
    refine ⟨((gl2CohomologyFunctor k 0).map eTower.inv).hom x, ?_⟩
    have hnatT : gl2H0ToBorelTwist k (gl2BaseChange k U) j
        (((gl2CohomologyFunctor k 0).map eTower.inv).hom x) =
        ((borelCohomologyFunctor k j).map (twistBModuleMap k eTower.inv (j : ℤ))).hom
          (gl2H0ToBorelTwist k (gl2BaseChange k W) j x) :=
      LinearMap.congr_fun (gl2H0ToBorelTwist_naturality k eTower.inv j) x
    rw [hnatT, hx]
    have heinv : twistBModuleMap k eTower.hom (j : ℤ) ≫ twistBModuleMap k eTower.inv (j : ℤ) =
        𝟙 _ := (twistBModuleIso eTower (j : ℤ)).hom_inv_id
    have hcomp : ((borelCohomologyFunctor k j).map (twistBModuleMap k eTower.inv (j : ℤ))).hom
        (((borelCohomologyFunctor k j).map (twistBModuleMap k eTower.hom (j : ℤ))).hom y) =
        ((borelCohomologyFunctor k j).map (twistBModuleMap k eTower.hom (j : ℤ) ≫
          twistBModuleMap k eTower.inv (j : ℤ))).hom y := by
      rw [(borelCohomologyFunctor k j).map_comp]; rfl
    rw [hcomp, heinv, (borelCohomologyFunctor k j).map_id]; rfl
  have hsurj_base := gl2H0ToBorelTwist_baseChange_surjective (ZMod 2) U j hsurj_k
    (gl2CohomologyBaseChangeMap_bijective_of_flat (R := ZMod 2) k U 0).2
    (borelCohomologyBaseChangeMap_bijective_of_flat (R := ZMod 2) k
      (twistBModule (ZMod 2) U (j : ℤ)) j).1
  have hsurj_z2 := surjective_of_baseChange_field (gl2H0ToBorelTwist (ZMod 2) U j) hsurj_base
  have hsubG1 := gl2Cohomology_subsingleton_of_isGoodIntModule (isGoodIntModule_of_finite ⟨hflat, ‹_›, halg⟩)
    Nat.one_pos
  have : Module.Flat ℤ W := hflat
  have : Module.Flat ℤ (twistBModule ℤ W (j : ℤ)) := twistBModule_flat W hflat (j : ℤ)
  exact gl2H0ToBorelTwist_baseChange_surjective ℤ W j hsurj_z2
    (gl2CohomologyBaseChangeMap_zmod_bijective_of_succ_subsingleton W 2 0 hsubG1).2
    (borelCohomologyBaseChangeMap_zmod_injective (twistBModule ℤ W (j : ℤ)) 2 j)

/-- **BS2 Lemma 7.8(1)**: for any good `ℤ`-module `V` and `j : ℕ`, `Hⁱ(B, V(j)) = 0` for `i > j`. -/
theorem lemma78_vanishing_gt {V : GL2Mod ℤ} (hV : IsGoodIntModule V) (j : ℕ) {i : ℕ}
    (hi : j < i) :
    Subsingleton (borelCohomology ℤ (twistBModule ℤ V (j : ℤ)) i) := by
  rcases hV with ⟨_, ι, _, W, incl, hinj, hsum, hW⟩
  obtain ⟨hinjB, hsumB⟩ := twistBModule_directSum W incl hinj hsum (j : ℤ)
  refine borelCohomology_subsingleton_of_isInternal (twistBModule ℤ V (j : ℤ))
    (fun α ↦ twistBModule ℤ (W α) (j : ℤ)) (fun α ↦ twistBModuleMap ℤ (incl α) (j : ℤ))
    hinjB hsumB i fun α ↦ ?_
  rcases hW α with ⟨hflat, hfin, halg⟩
  have : Module.Finite ℤ (twistBModule ℤ (W α) (j : ℤ)) := twistBModule_finite (W α) hfin (j : ℤ)
  have hfinB : @Module.Finite ℤ (borelCohomology ℤ (twistBModule ℤ (W α) (j : ℤ)) i) _ _
      (AddCommGroup.toIntModule _) := by
    convert borelCohomology_finite_of_finite_int (twistBModule ℤ (W α) (j : ℤ)) i
    exact Subsingleton.elim _ _
  refine @subsingleton_of_forall_zmod_tensor_subsingleton
      (borelCohomology ℤ (twistBModule ℤ (W α) (j : ℤ)) i) _ hfinB fun p _ ↦ ?_
  let k := AlgebraicClosure (ZMod p)
  have hk := borelCohomology_twist_subsingleton_of_hasGoodFiltration (halg k) (j := (j : ℤ)) (i := i)
    (fun a b hab ↦ borelCohomology_nabla_twist_subsingleton_of_gt k hab j hi)
  have hsub := borelCohomology_twist_zmod_subsingleton_of_finite (W α) hflat (j : ℤ) i p hk
  convert hsub; exact Subsingleton.elim _ _

/-- **BS2 Lemma 7.8(2)**: `H¹(B, V(1)) ≅ H⁰(GL₂, V)` naturally for all good `ℤ`-modules `V`. -/
theorem lemma78_degree_one_iso :
    ∃ e : ∀ (V : GL2Mod ℤ), IsGoodIntModule V →
        (borelCohomology ℤ (twistBModule ℤ V 1) 1 ≃ₗ[ℤ] gl2Cohomology ℤ V 0),
      ∀ {V₁ V₂ : GL2Mod ℤ} (h₁ : IsGoodIntModule V₁) (h₂ : IsGoodIntModule V₂) (f : V₁ ⟶ V₂)
        (x : borelCohomology ℤ (twistBModule ℤ V₁ 1) 1),
        e V₂ h₂ (((borelCohomologyFunctor ℤ 1).map (twistBModuleMap ℤ f 1)).hom x) =
          ((gl2CohomologyFunctor ℤ 0).map f).hom (e V₁ h₁ x) := by
  obtain ⟨eL, hL⟩ := exists_borelCohomology_twist_iso_gl2Cohomology_weyl ℤ 1 le_rfl 0
  obtain ⟨e₁⟩ := rightDerivedInd_twistChar_one ℤ
  obtain ⟨_, ⟨e₂⟩⟩ := rightDerivedInd_twistChar ℤ 1 le_rfl
  let eV (V : GL2Mod ℤ) : tensorGL2 ℤ V (weylSL ℤ (1 - 1)) ≅ V :=
    (tensorMapIso ℤ (Iso.refl V) (e₂.symm.trans e₁)).trans (tensorRidIso ℤ V)
  let e : ∀ (V : GL2Mod ℤ), IsGoodIntModule V →
      (borelCohomology ℤ (twistBModule ℤ V 1) 1 ≃ₗ[ℤ] gl2Cohomology ℤ V 0) := fun V hV ↦
    let _ : Module.Flat ℤ V := hV.1
    (eL V ≪≫ (gl2CohomologyFunctor ℤ 0).mapIso (eV V)).toLinearEquiv
  refine ⟨e, fun {V₁ V₂} h₁ h₂ f x ↦ ?_⟩
  let _ : Module.Flat ℤ V₁ := h₁.1
  let _ : Module.Flat ℤ V₂ := h₂.1
  let tf : tensorGL2 ℤ V₁ (weylSL ℤ (1 - 1)) ⟶ tensorGL2 ℤ V₂ (weylSL ℤ (1 - 1)) :=
    TauCeti.Comodule.Hom.tensorMap f (𝟙 (weylSL ℤ (1 - 1)))
  have hnatV : tf ≫ (eV V₂).hom = (eV V₁).hom ≫ f := tensor_hom_ext ℤ fun v w ↦ by
    let c : ℤ := (e₂.symm.trans e₁).hom w
    exact (map_smul f c v).symm
  have h1' : (eL V₂).hom.hom (((borelCohomologyFunctor ℤ 1).map (twistBModuleMap ℤ f 1)).hom x) =
      ((gl2CohomologyFunctor ℤ 0).map tf).hom ((eL V₁).hom.hom x) := congrArg (fun k ↦ k.hom x) (hL f)
  dsimp only [e, Iso.toLinearEquiv, Iso.trans_hom, Functor.mapIso_hom]
  change ((gl2CohomologyFunctor ℤ 0).map (eV V₂).hom).hom
      ((eL V₂).hom.hom (((borelCohomologyFunctor ℤ 1).map (twistBModuleMap ℤ f 1)).hom x)) =
    ((gl2CohomologyFunctor ℤ 0).map f).hom (((gl2CohomologyFunctor ℤ 0).map (eV V₁).hom).hom ((eL V₁).hom.hom x))
  rw [h1']
  change (((gl2CohomologyFunctor ℤ 0).map tf) ≫ (gl2CohomologyFunctor ℤ 0).map (eV V₂).hom).hom ((eL V₁).hom.hom x) =
    (((gl2CohomologyFunctor ℤ 0).map (eV V₁).hom) ≫ (gl2CohomologyFunctor ℤ 0).map f).hom ((eL V₁).hom.hom x)
  rw [← (gl2CohomologyFunctor ℤ 0).map_comp, ← (gl2CohomologyFunctor ℤ 0).map_comp, hnatV]

/-- **BS2 Lemma 7.8(3)**: for every `j ≥ 2` and every odd prime `p > 2`,
`Hʲ(B, V(j)) ⊗_ℤ 𝔽_p = 0`. -/
theorem lemma78_odd_prime_vanishing {V : GL2Mod ℤ} (hV : IsGoodIntModule V) {j : ℕ}
    (hj : 2 ≤ j) (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Subsingleton (ZMod p ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ V (j : ℤ)) j) := by
  rcases hV with ⟨_, ι, _, W, incl, hinj, hsum, hW⟩
  have hWsub : ∀ α, Subsingleton (ZMod p ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ (W α) (j : ℤ)) j) := by
    intro α
    rcases hW α with ⟨hflat, _, halg⟩
    let k := AlgebraicClosure (ZMod p)
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun h ↦
      Nat.not_dvd_of_pos_of_lt two_pos hp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr fun h ↦ by
      rw [← map_ofNat (algebraMap (ZMod p) k) 2, ← map_zero (algebraMap (ZMod p) k)] at h
      exact h2ne0 ((algebraMap (ZMod p) k).injective h)
    have hk := borelCohomology_twist_subsingleton_of_hasGoodFiltration (halg k) (j := (j : ℤ)) (i := j)
      (fun a b hab ↦ borelCohomology_nabla_twist_subsingleton_of_isUnit_two k h2 hab hj)
    exact borelCohomology_twist_zmod_subsingleton_of_finite (W α) hflat (j : ℤ) j p hk
  rw [subsingleton_iff_forall_eq 0]
  intro y
  induction y using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [ha, hb, add_zero]
  | tmul c b =>
    obtain ⟨s, f, hcb⟩ := borelCohomology_tmul_decomp W incl hinj hsum j p c b
    rw [hcb]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : (c ⊗ₜ[ℤ] f α : ZMod p ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ (W α) (j : ℤ)) j) = 0 :=
      @Subsingleton.elim _ (hWsub α) _ 0
    erw [h0, map_zero]; rfl

/-- **BS2 Lemma 7.8(4)** (fixed statement per `g2-oddclass_r1` / `ref-2_r1`, L652–653):
for every `j ≥ 2`, there is a **natural surjection** (functorial for all `GL₂`-module homomorphisms
`V₁ → V₂` between good `ℤ`-modules):
`s_{V, j} : H⁰(GL₂, V) ⊗_ℤ 𝔽₂ ↠ Hʲ(B, V(j)) ⊗_ℤ 𝔽₂`. -/
theorem lemma78_zmod2_natural_surjection {j : ℕ} (hj : 2 ≤ j) :
    ∃ s : ∀ (V : GL2Mod ℤ), IsGoodIntModule V →
        (ZMod 2 ⊗[ℤ] gl2Cohomology ℤ V 0 →ₗ[ZMod 2]
          ZMod 2 ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ V (j : ℤ)) j),
      (∀ (V : GL2Mod ℤ) (hV : IsGoodIntModule V), Function.Surjective (s V hV)) ∧
      (∀ {V₁ V₂ : GL2Mod ℤ} (h₁ : IsGoodIntModule V₁) (h₂ : IsGoodIntModule V₂) (f : V₁ ⟶ V₂)
        (x : ZMod 2 ⊗[ℤ] gl2Cohomology ℤ V₁ 0),
        s V₂ h₂ (((gl2CohomologyFunctor ℤ 0).map f).hom.baseChange (ZMod 2) x) =
          ((borelCohomologyFunctor ℤ j).map (twistBModuleMap ℤ f (j : ℤ))).hom.baseChange (ZMod 2)
            (s V₁ h₁ x)) := by
  let s : ∀ (V : GL2Mod ℤ), IsGoodIntModule V →
      (ZMod 2 ⊗[ℤ] gl2Cohomology ℤ V 0 →ₗ[ZMod 2]
        ZMod 2 ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ V (j : ℤ)) j) :=
    fun V _ ↦ (gl2H0ToBorelTwist ℤ V j).baseChange (ZMod 2)
  have hnat : ∀ {V₁ V₂ : GL2Mod ℤ} (f : V₁ ⟶ V₂) (x : ZMod 2 ⊗[ℤ] gl2Cohomology ℤ V₁ 0),
      (gl2H0ToBorelTwist ℤ V₂ j).baseChange (ZMod 2)
          (((gl2CohomologyFunctor ℤ 0).map f).hom.baseChange (ZMod 2) x) =
        ((borelCohomologyFunctor ℤ j).map (twistBModuleMap ℤ f (j : ℤ))).hom.baseChange (ZMod 2)
          ((gl2H0ToBorelTwist ℤ V₁ j).baseChange (ZMod 2) x) := by
    intro V₁ V₂ f x
    let mapF : ZMod 2 ⊗[ℤ] gl2Cohomology ℤ V₁ 0 →ₗ[ZMod 2] ZMod 2 ⊗[ℤ] gl2Cohomology ℤ V₂ 0 :=
      ((gl2CohomologyFunctor ℤ 0).map f).hom.baseChange (ZMod 2)
    let mapG : ZMod 2 ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ V₁ (j : ℤ)) j →ₗ[ZMod 2]
        ZMod 2 ⊗[ℤ] borelCohomology ℤ (twistBModule ℤ V₂ (j : ℤ)) j :=
      ((borelCohomologyFunctor ℤ j).map (twistBModuleMap ℤ f (j : ℤ))).hom.baseChange (ZMod 2)
    change (gl2H0ToBorelTwist ℤ V₂ j).baseChange (ZMod 2) (mapF x) =
      mapG ((gl2H0ToBorelTwist ℤ V₁ j).baseChange (ZMod 2) x)
    induction x using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
    | tmul c v =>
      simp only [mapF, mapG, LinearMap.baseChange_tmul]
      exact congrArg (c ⊗ₜ[ℤ] ·) (LinearMap.congr_fun (gl2H0ToBorelTwist_naturality ℤ f j) v)
  refine ⟨s, fun V hV ↦ ?_, fun _ _ f x ↦ hnat f x⟩
  rcases hV with ⟨_, ι, _, W, incl, hinj, hsum, hW⟩
  intro y
  change y ∈ LinearMap.range ((gl2H0ToBorelTwist ℤ V j).baseChange (ZMod 2))
  induction y using TensorProduct.inductionOn with
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | tmul c b =>
    obtain ⟨sf, f, hcb⟩ := borelCohomology_tmul_decomp W incl hinj hsum j 2 c b
    rw [hcb]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    obtain ⟨xα, hxα⟩ := gl2H0ToBorelTwist_zmod2_surj_of_finite (W α) (hW α) hj
      (AlgebraicClosure (ZMod 2)) (c ⊗ₜ[ℤ] f α)
    exact ⟨((gl2CohomologyFunctor ℤ 0).map (incl α)).hom.baseChange (ZMod 2) xα,
      (hnat (incl α) xα).trans (by erw [hxα]; rfl)⟩

end Lemma78

end RationalGL2
