module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.CocycleDuality
public import Lib.BrumerStark.RitterWeiss.CocycleDualityArtin
import Lib.BrumerStark.RitterWeiss.GlobalPlaceLattice
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# Cocycle Homomorphism Theorem for `DyadicCone` (DKSW Thm 2.3 / Thm 4.16, BS2 Thm 3.5)

Assembles `RitterWeiss.exists_splittingHom_for_placeChoice` and
`RitterWeiss.artin_smoothSIdeles_vanishes` to prove the exact statement of
`RitterWeissDatum₂.cocycleHom`: every `1`-cocycle `κ : Gal(L/F) → N` satisfying the local
conditions at `v₀ ∈ S`, `S \ {v₀}`, `T` (tame), and outside `S ∪ T` (unramified) induces a
`ℤ[Gal(H/F)]`-linear map `φ : DyadicCone F H S T C →ₗ[ℤ[G]] N` whose range is the
`ℤ[G]`-span of `κ(Gal(L/F)) ∪ {x_v : v ∈ S \ {v₀}}`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

section CocycleHom

open scoped Pointwise

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **DKSW Thm 2.3 / Thm 4.16 / BS2 Thm 3.5 (`RitterWeissDatum₂.cocycleHom`)**: given a finite
`ℤ[G]`-module `N`, finite Galois `L / F` containing `H`, and `1`-cocycle `κ : Gal(L/F) → N`
satisfying the local conditions at `S`, `T`, and outside `S ∪ T`, there exists a
`ℤ[G]`-linear homomorphism `φ : DyadicCone F H S T C →ₗ[ℤ[G]] N` with
`range φ = span(range κ ∪ {x_v : v ∈ S \ {v₀}})`. -/
theorem dyadicCone_cocycleHom
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (v₀ : HeightOneSpectrum (𝓞 F)) (wt : HeightOneSpectrum (𝓞 F) → Ideal (𝓞 L))
    (x : HeightOneSpectrum (𝓞 F) → N)
    (hv₀ : v₀ ∈ S)
    (hwt : ∀ v ∈ S, (wt v).IsPrime ∧ (wt v).LiesOver v.asIdeal)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (hκ_v₀ : ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v₀) → κ g = 0)
    (hκ_S : ∀ v ∈ S, v ≠ v₀ → ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v) →
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x v - x v)
    (hκ_T : ∀ v ∈ T, ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q ^ 2) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (hκ_unr : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v ∉ T →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q) →
      κ (AlgEquiv.restrictScalars F τ) = 0) :
    ∃ φ : DyadicCone F H S T C →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] N,
      LinearMap.range φ = Submodule.span (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (Set.range κ ∪ x '' ((S : Set (HeightOneSpectrum (𝓞 F))) \ {v₀})) := by
  classical
  have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
  let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
  obtain ⟨f, hf_range, hf_lift, hf_artin, hf_local⟩ :=
    exists_splittingHom_for_placeChoice F H C N L κ hκ (cocycleOnAbelianization F H N L κ hκ)
      (fun _ ↦ rfl)
  have hκ_one : κ 1 = 0 := by
    have h := hκ 1 1
    rw [mul_one, map_one, ← MonoidAlgebra.one_def, one_smul] at h
    exact left_eq_add.mp h
  have hκ_inv (σ : L ≃ₐ[F] L) :
      κ σ⁻¹ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ⁻¹) (1 : ℤ) • κ σ = 0 := by
    have h := hκ σ⁻¹ σ
    rw [inv_mul_cancel, hκ_one] at h
    exact h.symm
  have hsmul_ideal (g : L ≃ₐ[F] L) (Q : Ideal (𝓞 L)) :
      g • Q = Ideal.map (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom Q := by
    rw [Ideal.pointwise_smul_def]
    rfl
  have hκ_conj (σ g : L ≃ₐ[F] L) (x₀ : N)
      (h : κ (σ⁻¹ * g * σ) =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ⁻¹ * g * σ)) (1 : ℤ) • x₀ - x₀) :
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) •
          (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • x₀ - κ σ) -
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • x₀ - κ σ) := by
    have hmul : g * σ = σ * (σ⁻¹ * g * σ) := by group
    have h1 := hκ g σ
    have h2 := hκ σ (σ⁻¹ * g * σ)
    rw [hmul] at h1
    have h3 : κ g + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • κ σ =
        κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ (σ⁻¹ * g * σ) :=
      h1.symm.trans h2
    rw [h, smul_sub, smul_smul, MonoidAlgebra.single_mul_single, mul_one,
      ← map_mul, ← hmul, map_mul,
      show MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g *
          AlgEquiv.restrictNormalHom H σ) (1 : ℤ) =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) *
          MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) by
        rw [MonoidAlgebra.single_mul_single, mul_one],
      ← smul_smul] at h3
    have h4 := eq_sub_of_add_eq h3
    rw [h4, smul_sub]
    abel
  let Q_of (v : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 L) :=
    (HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L) (C.wFin v).1).choose
  have hQ_under (v : HeightOneSpectrum (𝓞 F)) : (Q_of v).under (𝓞 H) = (C.wFin v).1 :=
    (HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L) (C.wFin v).1).choose_spec
  have hQ_overH (v : HeightOneSpectrum (𝓞 F)) : (Q_of v).asIdeal.LiesOver (C.wFin v).1.asIdeal :=
    ⟨congrArg HeightOneSpectrum.asIdeal (hQ_under v).symm⟩
  have hQ_overF (v : HeightOneSpectrum (𝓞 F)) : (Q_of v).asIdeal.LiesOver v.asIdeal := by
    have := hQ_overH v
    have := (C.wFin v).2
    exact Ideal.LiesOver.trans (Q_of v).asIdeal (C.wFin v).1.asIdeal v.asIdeal
  let x₀ (v : HeightOneSpectrum (𝓞 F)) : N := if v = v₀ then 0 else x v
  have hx₀ (v : S) (g : L ≃ₐ[F] L) (hg : IsInDecompGroup g (wt v.1)) :
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x₀ v.1 - x₀ v.1 := by
    by_cases hv : v.1 = v₀
    · simp only [x₀, hv, ↓reduceIte, smul_zero, sub_self]
      exact hκ_v₀ g (hv ▸ hg)
    · simp only [x₀, hv, ↓reduceIte]
      exact hκ_S v.1 v.2 hv g hg
  have hσ_exists (v : S) : ∃ σ : L ≃ₐ[F] L, σ • wt v.1 = (Q_of v.1).asIdeal := by
    have := (hwt v.1 v.2).1
    have := (hwt v.1 v.2).2
    have := (Q_of v.1).isPrime
    have := hQ_overF v.1
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal (wt v.1) (Q_of v.1).asIdeal (L ≃ₐ[F] L)
  let σ_of (v : S) : L ≃ₐ[F] L := (hσ_exists v).choose
  have hσ_spec (v : S) : σ_of v • wt v.1 = (Q_of v.1).asIdeal := (hσ_exists v).choose_spec
  let x'_of (v : S) : N :=
    MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ_of v)) (1 : ℤ) • x₀ v.1 - κ (σ_of v)
  have hx'_spec (v : S) (g : L ≃ₐ[F] L) (hg : IsInDecompGroup g (Q_of v.1).asIdeal) :
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x'_of v - x'_of v := by
    refine hκ_conj (σ_of v) g (x₀ v.1) ?_
    have hg' : IsInDecompGroup ((σ_of v)⁻¹ * g * σ_of v) (wt v.1) := by
      rw [IsInDecompGroup, ← hsmul_ideal, mul_smul, mul_smul, hσ_spec v]
      rw [IsInDecompGroup, ← hsmul_ideal] at hg
      rw [hg, ← hσ_spec v, ← mul_smul, inv_mul_cancel, one_smul]
    exact hx₀ v _ hg'
  have hc_exists (v : S) :
      ∃ c_v : IdeleClassGroup (𝓞 H) H,
        let n_v : N := f (repHomAsLinear
          (Rep.splittingModuleIncl (ClassFieldTheory.ideleClassRep F H) (globalFundamentalClass F H))
          ((ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))
        ∀ x_loc : letI := (C.wFin v.1).2;
            (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V,
          let y : (globalSplittingModule F H).ρ.asModule :=
            (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x_loc)
          f y = splittingToGroupRing F H y • (x'_of v + n_v) := by
    have := (Q_of v.1).isPrime
    have := hQ_overH v.1
    obtain ⟨c_v, hc_v⟩ := hf_local v.1 (Q_of v.1).asIdeal
    exact ⟨c_v, fun x_loc ↦ hc_v (x'_of v) (hx'_spec v) x_loc⟩
  let c_of (v : S) : IdeleClassGroup (𝓞 H) H := (hc_exists v).choose
  let n_of (v : S) : N := f (repHomAsLinear
    (Rep.splittingModuleIncl (ClassFieldTheory.ideleClassRep F H) (globalFundamentalClass F H))
    ((ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul (c_of v))))
  have hc_spec (v : S) :
      ∀ x_loc : letI := (C.wFin v.1).2;
          (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V,
        let y : (globalSplittingModule F H).ρ.asModule :=
          (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x_loc)
        f y = splittingToGroupRing F H y • (x'_of v + n_of v) :=
    (hc_exists v).choose_spec
  let z_of (v : S) : N := x'_of v + n_of v
  let φ_ker : coneKer F H S →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] N :=
    { toFun := fun p ↦ f p.1.1 + ∑ v : S, p.1.2 v • z_of v
      map_add' := fun p q ↦ by
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
          add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p ↦ by
        simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, map_smul, mul_smul, Finset.smul_sum, smul_add] }
  have hrel : coneRelSubmodule F H S T C ≤ LinearMap.ker φ_ker := by
    rw [coneRelSubmodule, Submodule.span_le]
    rintro u (⟨j, rfl⟩ | ⟨v, x_loc, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      change f (ideleClassToConeKer F H S (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)).1.1 +
        ∑ w : S, (ideleClassToConeKer F H S (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)).1.2 w • z_of w = 0
      have hb : (ideleClassToConeKer F H S (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)).1.2 = 0 := rfl
      rw [hb]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      let j' : smoothSIdeles F H S T :=
        Additive.toMul ((smoothSIdelesRep F H S T).ρ.asModuleEquiv j)
      have hj' : repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j =
          (ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm
            (Additive.ofMul (j'.1 : IdeleClassGroup (𝓞 H) H)) :=
        congrArg (ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm
          (ClassFieldTheory.idelesToIdeleClass_hom_apply (K := F) (L := H)
            (Additive.ofMul (j'.1 : IdeleGroup (𝓞 H) H)))
      change f (repHomAsLinear (Rep.splittingModuleIncl (ClassFieldTheory.ideleClassRep F H)
          (globalFundamentalClass F H))
        (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)) = 0
      rw [hj']
      exact hf_artin (j'.1 : IdeleClassGroup (𝓞 H) H)
        (artin_smoothSIdeles_vanishes F H S T N L κ v₀ wt x hv₀ hwt hκ hκ_v₀ hκ_S hκ_T hκ_unr j')
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      change f (localRelElem F H S C v x_loc).1.1 +
        ∑ w : S, (localRelElem F H S C v x_loc).1.2 w • z_of w = 0
      dsimp only [localRelElem]
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Pi.single_apply, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hc_spec v x_loc]
      simp [z_of]
  let φ : DyadicCone F H S T C →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] N :=
    Submodule.liftQ (coneRelSubmodule F H S T C) φ_ker hrel
  refine ⟨φ, le_antisymm ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
    change φ_ker p ∈ _
    have h_incl : LinearMap.range f ≤ Submodule.span (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (Set.range κ ∪ x '' ((S : Set (HeightOneSpectrum (𝓞 F))) \ {v₀})) := by
      rw [hf_range]
      exact Submodule.span_mono Set.subset_union_left
    have hz_mem (v : S) : z_of v ∈ Submodule.span (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (Set.range κ ∪ x '' ((S : Set (HeightOneSpectrum (𝓞 F))) \ {v₀})) := by
      refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (h_incl ⟨_, rfl⟩)
      · refine Submodule.smul_mem _ _ ?_
        by_cases hv : v.1 = v₀
        · simp only [x₀, hv, ↓reduceIte, Submodule.zero_mem]
        · simp only [x₀, hv, ↓reduceIte]
          exact Submodule.subset_span (Or.inr ⟨v.1, ⟨v.2, hv⟩, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨σ_of v, rfl⟩)
    exact Submodule.add_mem _ (h_incl ⟨p.1.1, rfl⟩)
      (Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hz_mem v))
  · rw [Submodule.span_le]
    have hrange_eq : ∀ p : coneKer F H S, φ_ker p ∈ LinearMap.range φ := fun p ↦
      ⟨(coneRelSubmodule F H S T C).mkQ p, rfl⟩
    have hn_mem (c : IdeleClassGroup (𝓞 H) H) :
        f (repHomAsLinear (Rep.splittingModuleIncl (ClassFieldTheory.ideleClassRep F H)
            (globalFundamentalClass F H))
          ((ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) ∈
          LinearMap.range φ := by
      let p : coneKer F H S :=
        ideleClassToConeKer F H S
          ((ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))
      have hp : φ_ker p = f (repHomAsLinear
          (Rep.splittingModuleIncl (ClassFieldTheory.ideleClassRep F H) (globalFundamentalClass F H))
          ((ClassFieldTheory.ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) := by
        change f p.1.1 + ∑ w : S, p.1.2 w • z_of w = _
        have hb : p.1.2 = 0 := rfl
        rw [hb]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        rfl
      rw [← hp]
      exact hrange_eq p
    let v₀S : S := ⟨v₀, hv₀⟩
    have hdiff_mem (σ : L ≃ₐ[F] L) :
        κ σ - (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
          MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) • x'_of v₀S ∈ LinearMap.range φ := by
      obtain ⟨y, hy_f, hy_split⟩ := hf_lift σ
      let p : coneKer F H S :=
        ⟨(y, -Pi.single v₀S (splittingToGroupRing F H y)), by
          rw [LinearMap.mem_ker]
          change splittingToGroupRing F H y +
            ∑ w : S, (-Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v₀S
              (splittingToGroupRing F H y)) w = 0
          simp [Pi.neg_apply, Finset.sum_neg_distrib]⟩
      have hp : φ_ker p =
          (κ σ - (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
            MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) • x'_of v₀S) -
            (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
              MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) • n_of v₀S := by
        change f y + ∑ w : S, (-Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v₀S
            (splittingToGroupRing F H y)) w • z_of w = _
        rw [Finset.sum_eq_single v₀S
          (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [Pi.neg_apply, Pi.single_eq_same, neg_smul, hy_f, hy_split, z_of, smul_add]
        abel
      have hp_mem : φ_ker p ∈ LinearMap.range φ := hrange_eq p
      rw [hp] at hp_mem
      have hn0 : (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
          MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) • n_of v₀S ∈ LinearMap.range φ :=
        Submodule.smul_mem _ _ (hn_mem (c_of v₀S))
      simpa using Submodule.add_mem _ hp_mem hn0
    have hκσ₀ : κ (σ_of v₀S) ∈ LinearMap.range φ := by
      have h := hdiff_mem (σ_of v₀S)⁻¹
      have hx'₀ : x'_of v₀S = -κ (σ_of v₀S) := by
        simp only [x'_of, v₀S, x₀, ↓reduceIte, smul_zero, zero_sub]
      rw [hx'₀, sub_smul, ← MonoidAlgebra.one_def, one_smul, smul_neg] at h
      have h_eq : κ (σ_of v₀S)⁻¹ -
          (-(MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ_of v₀S)⁻¹) (1 : ℤ) •
            κ (σ_of v₀S)) - -κ (σ_of v₀S)) = -κ (σ_of v₀S) := by
        have h0 := hκ_inv (σ_of v₀S)
        calc _ = (κ (σ_of v₀S)⁻¹ +
              MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ_of v₀S)⁻¹) (1 : ℤ) •
                κ (σ_of v₀S)) - κ (σ_of v₀S) := by abel
          _ = 0 - κ (σ_of v₀S) := by rw [h0]
          _ = -κ (σ_of v₀S) := zero_sub _
      rw [h_eq] at h
      exact (Submodule.neg_mem_iff _).mp h
    have hκ_mem (τ : L ≃ₐ[F] L) : κ τ ∈ LinearMap.range φ := by
      have h := hdiff_mem (τ * (σ_of v₀S)⁻¹)
      have hx'₀ : x'_of v₀S = -κ (σ_of v₀S) := by
        simp only [x'_of, v₀S, x₀, ↓reduceIte, smul_zero, zero_sub]
      rw [hx'₀, sub_smul, ← MonoidAlgebra.one_def, one_smul, smul_neg] at h
      have hcoc := hκ (τ * (σ_of v₀S)⁻¹) (σ_of v₀S)
      rw [mul_assoc, inv_mul_cancel, mul_one] at hcoc
      have h_eq : κ (τ * (σ_of v₀S)⁻¹) -
          (-(MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (τ * (σ_of v₀S)⁻¹)) (1 : ℤ) •
            κ (σ_of v₀S)) - -κ (σ_of v₀S)) = κ τ - κ (σ_of v₀S) := by
        calc _ = (κ (τ * (σ_of v₀S)⁻¹) +
              MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (τ * (σ_of v₀S)⁻¹)) (1 : ℤ) •
                κ (σ_of v₀S)) - κ (σ_of v₀S) := by abel
          _ = κ τ - κ (σ_of v₀S) := by rw [← hcoc]
      rw [h_eq] at h
      simpa using Submodule.add_mem _ h hκσ₀
    rintro y (⟨τ, rfl⟩ | ⟨v, ⟨hvS, hvne⟩, rfl⟩)
    · exact hκ_mem τ
    · let vS : S := ⟨v, hvS⟩
      have hne : vS ≠ v₀S := fun h ↦ hvne (congrArg Subtype.val h)
      let b : S → MonoidAlgebra ℤ (GalG F H) :=
        Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) vS (1 : MonoidAlgebra ℤ (GalG F H)) -
          Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v₀S (1 : MonoidAlgebra ℤ (GalG F H))
      let p : coneKer F H S :=
        ⟨(0, b), by
          rw [LinearMap.mem_ker]
          change splittingToGroupRing F H 0 + ∑ w : S, b w = 0
          simp [b, Pi.sub_apply, Finset.sum_sub_distrib]⟩
      have hp : φ_ker p = z_of vS - z_of v₀S := by
        change f 0 + ∑ w : S, (Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) vS 1 w -
            Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v₀S 1 w) • z_of w = _
        simp only [map_zero, zero_add, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
          ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp_mem : φ_ker p ∈ LinearMap.range φ := hrange_eq p
      rw [hp] at hp_mem
      have hz0 : z_of v₀S ∈ LinearMap.range φ := by
        dsimp only [z_of, x'_of, v₀S]
        simp only [x₀, ↓reduceIte, smul_zero, zero_sub]
        exact Submodule.add_mem _ (Submodule.neg_mem _ hκσ₀) (hn_mem (c_of v₀S))
      have hzS : z_of vS ∈ LinearMap.range φ := by
        simpa using Submodule.add_mem _ hp_mem hz0
      have hsmul_x : MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ_of vS)) (1 : ℤ) • x v ∈
          LinearMap.range φ := by
        have hx' : x'_of vS ∈ LinearMap.range φ := by
          have := Submodule.sub_mem _ hzS (hn_mem (c_of vS))
          simpa [z_of, n_of] using this
        have hv_ne : v ≠ v₀ := hvne
        have hx_eq : MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ_of vS)) (1 : ℤ) • x v =
            x'_of vS + κ (σ_of vS) := by
          simp only [x'_of, vS, x₀, hv_ne, ↓reduceIte, sub_add_cancel]
        rw [hx_eq]
        exact Submodule.add_mem _ hx' (hκ_mem (σ_of vS))
      have hinv := Submodule.smul_mem (LinearMap.range φ)
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (σ_of vS))⁻¹ (1 : ℤ)) hsmul_x
      rwa [smul_smul, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel,
        ← MonoidAlgebra.one_def, one_smul] at hinv

end CocycleHom

end Lib.BrumerStark.DyadicRW
