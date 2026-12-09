module

public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.RingTheory.Affinoid.QuotientNorm
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Mathlib.Tactic.TypeStar

/-!
# Étale Hensel Lifting and Bounded Čech Splitting on Standard Rational Covers

Combines `Lib.AlgebraicGeometry.Degeneration.MvNewtonHensel` with bounded-norm degree-1 Čech
cocycle splitting on standard rational covers (`exists_bounded_splitting_cocycle_of_standardCover`)
for Bosch–Lütkebohmert (1984) Theorem 2.1.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TauCeti

/-- **Bounded-norm degree-1 Čech cocycle splitting on standard rational covers**: equipping
sections on `U t` and `U t₁ ⊓ U t₂` with their canonical affinoid residue norms
`IsAffinoidAlgebra.residueNormedCommRing`, there exists `C > 0` depending only on `(K, A, T, U)`
such that every Čech 1-cocycle `c` splits as `c = d⁰ h` with `‖h t‖ ≤ C * ⨆ p, ‖c p.1 p.2‖`. -/
theorem exists_bounded_splitting_cocycle_of_standardCover {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormedAlgebra K A] [CompleteSpace A] [Fact (IsAffinoidAlgebra K A)] {T : Finset A}
    (hT : T.Nonempty) (hspan : Ideal.span (T : Set A) = ⊤) (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t) :
    letI : ∀ V : AffinoidSubdomain K A, NormedCommRing V.sections :=
      fun V ↦ V.isAffinoidAlgebra.residueNormedCommRing
    ∃ C > 0, ∀ c : ∀ t₁ t₂ : T, (U t₁ ⊓ U t₂).sections,
      (∀ t₁ t₂ t₃ : T,
        AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂) (c t₁ t₂) +
          AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
            U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃) (c t₂ t₃) =
          AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃) (c t₁ t₃)) →
      ∃ h : ∀ t : T, (U t).sections,
        (∀ t₁ t₂ : T,
          AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (h t₁) -
            AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (h t₂) = c t₁ t₂) ∧
        ∀ t : T, ‖h t‖ ≤ C * (⨆ p : T × T, ‖c p.1 p.2‖) := by
  let _ : ∀ V : AffinoidSubdomain K A, NormedCommRing V.sections :=
    fun V ↦ V.isAffinoidAlgebra.residueNormedCommRing
  let _ : ∀ V : AffinoidSubdomain K A, NormedAlgebra K V.sections :=
    fun V ↦ V.isAffinoidAlgebra.residueNormedAlgebra
  have _ : ∀ V : AffinoidSubdomain K A, IsUltrametricDist V.sections :=
    fun V ↦ V.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing
  have _ : ∀ V : AffinoidSubdomain K A, CompleteSpace V.sections :=
    fun V ↦ V.isAffinoidAlgebra.completeSpace_residueNormedCommRing
  have _ : ∀ V : AffinoidSubdomain K A, IsNoetherianRing V.sections :=
    fun V ↦ V.isAffinoidAlgebra.isNoetherianRing
  let C0 := ∀ t : T, (U t).sections
  let C1 := ∀ p : T × T, (U p.1 ⊓ U p.2).sections
  let C2 := ∀ q : T × T × T, (U q.1 ⊓ U q.2.1 ⊓ U q.2.2).sections
  let resCLM {V W : AffinoidSubdomain K A} (h : V ≤ W) : W.sections →L[K] V.sections :=
    { toFun := AffinoidSubdomain.restrict h
      map_add' := map_add _
      map_smul' := map_smul _
      cont := V.isAffinoidAlgebra.continuous_algHom (AffinoidSubdomain.restrict h) }
  let d0 : C0 →L[K] C1 := ContinuousLinearMap.pi fun p ↦
    (resCLM inf_le_left).comp (ContinuousLinearMap.proj p.1) -
      (resCLM inf_le_right).comp (ContinuousLinearMap.proj p.2)
  let d1 : C1 →L[K] C2 := ContinuousLinearMap.pi fun q ↦
    (resCLM (inf_le_left : U q.1 ⊓ U q.2.1 ⊓ U q.2.2 ≤ U q.1 ⊓ U q.2.1)).comp
        (ContinuousLinearMap.proj (q.1, q.2.1)) +
      (resCLM (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        U q.1 ⊓ U q.2.1 ⊓ U q.2.2 ≤ U q.2.1 ⊓ U q.2.2)).comp
        (ContinuousLinearMap.proj (q.2.1, q.2.2)) -
      (resCLM (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        U q.1 ⊓ U q.2.1 ⊓ U q.2.2 ≤ U q.1 ⊓ U q.2.2)).comp
        (ContinuousLinearMap.proj (q.1, q.2.2))
  have hd0_apply (h : C0) (p : T × T) : d0 h p = AffinoidSubdomain.restrict inf_le_left (h p.1) -
      AffinoidSubdomain.restrict inf_le_right (h p.2) := rfl
  have hd1_apply (c : C1) (q : T × T × T) : d1 c q =
      AffinoidSubdomain.restrict (inf_le_left : U q.1 ⊓ U q.2.1 ⊓ U q.2.2 ≤ U q.1 ⊓ U q.2.1) (c (q.1, q.2.1)) +
      AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        U q.1 ⊓ U q.2.1 ⊓ U q.2.2 ≤ U q.2.1 ⊓ U q.2.2) (c (q.2.1, q.2.2)) -
      AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        U q.1 ⊓ U q.2.1 ⊓ U q.2.2 ≤ U q.1 ⊓ U q.2.2) (c (q.1, q.2.2)) := rfl
  let Z1 : Submodule K C1 := LinearMap.ker d1.toLinearMap
  have hZ1_closed : IsClosed (Z1 : Set C1) := isClosed_singleton.preimage d1.continuous
  have _ : CompleteSpace Z1 := hZ1_closed.completeSpace_coe
  have hd0_mem : ∀ h : C0, d0 h ∈ Z1 := fun h ↦ funext fun q ↦ by
    change ((d1 (d0 h)) q : (U q.1 ⊓ U q.2.1 ⊓ U q.2.2).sections) = 0
    rw [hd1_apply, hd0_apply, hd0_apply, hd0_apply]
    simp only [map_sub, ← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp]
    abel
  let d0Z : C0 →L[K] Z1 := d0.codRestrict Z1 hd0_mem
  have hd0Z_surj : Function.Surjective d0Z := fun ⟨c', hc'⟩ ↦ by
    have hc : ∀ t₁ t₂ t₃ : T, _ := fun t₁ t₂ t₃ ↦ sub_eq_zero.mp (congr_fun hc' (t₁, t₂, t₃))
    obtain ⟨h, hh⟩ := exists_splitting_cocycle_of_standardCover_add hT hspan U hU
      (fun t₁ t₂ ↦ c' (t₁, t₂)) hc
    exact ⟨h, Subtype.ext (funext fun p ↦ hh p.1 p.2)⟩
  obtain ⟨C, hC_pos, hpre⟩ := d0Z.exists_preimage_norm_le hd0Z_surj
  refine ⟨C, hC_pos, fun c hc ↦ ?_⟩
  let z : Z1 := ⟨fun p ↦ c p.1 p.2, funext fun q ↦ sub_eq_zero.mpr (hc q.1 q.2.1 q.2.2)⟩
  obtain ⟨h, hh_eq, hh_norm⟩ := hpre z
  have _ : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  refine ⟨h, fun t₁ t₂ ↦ congr_fun (congrArg Subtype.val hh_eq) (t₁, t₂), fun t ↦ ?_⟩
  have hz_le : ‖z‖ ≤ ⨆ p : T × T, ‖c p.1 p.2‖ := by
    change ‖(z : C1)‖ ≤ _
    exact (pi_norm_le_iff_of_nonneg (le_ciSup_of_le
      (Set.finite_range (fun p : T × T ↦ ‖c p.1 p.2‖)).bddAbove
      (Classical.arbitrary (T × T)) (norm_nonneg _))).2 fun p ↦
      le_ciSup (Set.finite_range (fun p : T × T ↦ ‖c p.1 p.2‖)).bddAbove p
  exact (norm_le_pi_norm h t).trans (hh_norm.trans (mul_le_mul_of_nonneg_left hz_le hC_pos.le))

end Lib.AlgebraicGeometry.Degeneration
