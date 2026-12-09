module

public import Lib.Shimura.GoodReduction.GaussSums
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dual torsion, Weil pairing, maximal isotropic Lagrangians & canonical theta bases

For ANY `New.ThetaTori.IsHermitianAction L B F β` on a `FinComplexSpace V` with full-rank lattice
`L` (no auxiliary root-of-unity or `New.PEL` hypotheses):
* defines the finite dual torsion group `T = B.dualLattice ⧸ L` and its alternating non-degenerate
  Weil pairing `e(x, y) = B.riemannPhase x y`,
* proves existence of a maximal isotropic Lagrangian subgroup `Λ ≤ T` (self-contained Zorn proof)
  containing the `r`-torsion after scaling `B ↦ r² • B`,
* shows that the theta space on the Lagrangian lattice `L_Λ` is **1-dimensional** (`dim_ℂ = 1`),
* constructs canonical theta coordinates `θ_t = h.normShift t.out θ₀` (`t ∈ T`), proving they
  span `(r² • B).thetaSpace h.multiplier` and have **no common zero** for `r ≥ 2`.
-/

@[expose] public section

noncomputable section

open Complex Submodule QuotientAddGroup
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section DualTorsionAndLagrangian

variable {V : Type} [New.FinComplexSpace V] {L : Submodule ℤ V}

/-- The finite dual torsion quotient `T = B.dualLattice ⧸ L` of a polarized complex torus. -/
abbrev CarayolDualTorsion (B : New.ThetaTori.LatticeForm L) : Type :=
  B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup

/-- Preimage lattice `L_Λ ⊆ B.dualLattice` of a subgroup `Λ ≤ CarayolDualTorsion B`, viewed as a
`ℤ`-submodule of `V`. -/
def lagrangianLattice (B : New.ThetaTori.LatticeForm L) (Λ : AddSubgroup (CarayolDualTorsion B)) :
    Submodule ℤ V :=
  (Λ.comap (QuotientAddGroup.mk' (L.submoduleOf B.dualLattice).toAddSubgroup)).toIntSubmodule.map
    B.dualLattice.subtype

/-- Canonical theta coordinate `θ_t` indexed by `t ∈ CarayolDualTorsion B`: the normalized
translate `h.normShift t.out θ₀` of a Lagrangian theta function `θ₀`. -/
def carayolThetaCoord {R : Type} [CommRing R] [StarRing R] [IsDomain R] [Module.Finite ℤ R]
    {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
    (h : New.ThetaTori.IsHermitianAction L B F β) (θ₀ : V → ℂ)
    (t : CarayolDualTorsion B) : V → ℂ :=
  h.normShift (t.out : V) θ₀

end DualTorsionAndLagrangian

section LagrangianTheorems

variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
  {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}

private lemma mem_lagrangianLattice_iff {V : Type} [New.FinComplexSpace V] {L : Submodule ℤ V}
    {B : New.ThetaTori.LatticeForm L} {Λ : AddSubgroup (CarayolDualTorsion B)} {v : V} :
    v ∈ lagrangianLattice B Λ ↔ ∃ hv : v ∈ B.dualLattice, QuotientAddGroup.mk ⟨v, hv⟩ ∈ Λ := by
  simp only [lagrangianLattice, Submodule.mem_map, Submodule.coe_subtype]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ ⟨hxv ▸ x.prop, by subst hxv; exact hx⟩,
    fun ⟨hv, hx⟩ ↦ ⟨⟨v, hv⟩, hx, rfl⟩⟩

private lemma pairing_add_skew {A G : Type*} [AddCommGroup A] [CommGroup G] (e : A → A → G)
    (h_sub : ∀ x y z : A, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y)
    (h_alt : ∀ x : A, e x x = 1) :
    (∀ x y z : A, e (x + y) z = e x z * e y z ∧ e z (x + y) = e z x * e z y) ∧
    (∀ x y : A, e y x = (e x y)⁻¹) := by
  have h0l (z : A) : e 0 z = 1 := by simpa using (h_sub 0 0 z).1
  have h0r (z : A) : e z 0 = 1 := by simpa using (h_sub 0 0 z).2
  have hnl (x z : A) : e (-x) z = (e x z)⁻¹ := by simpa [h0l] using (h_sub 0 x z).1
  have hnr (x z : A) : e z (-x) = (e z x)⁻¹ := by simpa [h0r] using (h_sub 0 x z).2
  have hadd (x y z : A) : e (x + y) z = e x z * e y z ∧ e z (x + y) = e z x * e z y := by
    refine ⟨?_, ?_⟩
    · simpa [sub_neg_eq_add, hnl, div_eq_mul_inv] using (h_sub x (-y) z).1
    · simpa [sub_neg_eq_add, hnr, div_eq_mul_inv] using (h_sub x (-y) z).2
  refine ⟨hadd, fun x y ↦ eq_inv_of_mul_eq_one_left ?_⟩
  have h := h_alt (x + y)
  rw [(hadd x y (x + y)).1, (hadd x y x).2, (hadd x y y).2, h_alt x, h_alt y, one_mul, mul_one] at h
  exact mul_comm (e x y) (e y x) ▸ h

/-- Self-contained Zorn existence of a maximal isotropic subgroup (Lagrangian) for any alternating
bimultiplicative pairing `e : A → A → G` on an abelian group `A`. -/
theorem carayol_exists_lagrangian {A G : Type*} [AddCommGroup A] [CommGroup G] (e : A → A → G)
    (h_sub : ∀ x y z : A, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y)
    (h_alt : ∀ x : A, e x x = 1) (S : Set A) (hS : IsChain (fun x y : A ↦ e x y = 1) S) :
    ∃ Λ : AddSubgroup A, S ⊆ Λ ∧ ∀ x : A, x ∈ Λ ↔ ∀ y ∈ Λ, e x y = 1 := by
  obtain ⟨hadd, hskew⟩ := pairing_add_skew e h_sub h_alt
  have h0l (z : A) : e 0 z = 1 := by simpa using (h_sub 0 0 z).1
  have h0r (z : A) : e z 0 = 1 := by simpa using (h_sub 0 0 z).2
  have h_symm (x y : A) : e x y = 1 ↔ e y x = 1 := by rw [hskew, inv_eq_one]
  let 𝒞 : Set (Set A) := {T | S ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, e x y = 1}
  have hS_mem : S ∈ 𝒞 := ⟨Set.Subset.rfl, fun x hx y hy ↦ by
    rcases eq_or_ne x y with rfl | hne
    · exact h_alt x
    · exact (hS hx hy hne).elim id (h_symm x y).mpr⟩
  obtain ⟨M, hSM, hM_mem, hM_max⟩ := zorn_subset_nonempty 𝒞 (fun c hc_sub hc_chain ⟨T₀, hT₀⟩ ↦
    ⟨⋃₀ c, ⟨(hc_sub hT₀).1.trans (Set.subset_sUnion_of_mem hT₀), fun x hx y hy ↦ by
      obtain ⟨T₁, hT₁, hx₁⟩ := hx
      obtain ⟨T₂, hT₂, hy₂⟩ := hy
      rcases hc_chain.total hT₁ hT₂ with h12 | h21
      · exact (hc_sub hT₂).2 x (h12 hx₁) y hy₂
      · exact (hc_sub hT₁).2 x hx₁ y (h21 hy₂)⟩, fun T hT ↦ Set.subset_sUnion_of_mem hT⟩) S hS_mem
  have hM_iso := hM_mem.2
  have hnl (x z : A) : e (-x) z = (e x z)⁻¹ := by simpa [h0l] using (h_sub 0 x z).1
  have hnr (x z : A) : e z (-x) = (e z x)⁻¹ := by simpa [h0r] using (h_sub 0 x z).2
  have h_closure_iso (T : Set A) (hT : ∀ x ∈ T, ∀ y ∈ T, e x y = 1) :
      ∀ x ∈ AddSubgroup.closure T, ∀ y ∈ AddSubgroup.closure T, e x y = 1 := by
    intro x hx y hy
    induction hx using AddSubgroup.closure_induction generalizing y with
    | mem x hx =>
      induction hy using AddSubgroup.closure_induction with
      | mem y hy => exact hT x hx y hy
      | zero => exact h0r x
      | add a b _ _ ha hb => rw [(hadd a b x).2, ha, hb, one_mul]
      | neg a _ ha => rw [hnr, ha, inv_one]
    | zero => exact h0l y
    | add a b _ _ ha hb => rw [(hadd a b y).1, ha y hy, hb y hy, one_mul]
    | neg a _ ha => rw [hnl, ha y hy, inv_one]
  let Λ : AddSubgroup A := AddSubgroup.closure M
  have hM_eq : (Λ : Set A) = M := Set.Subset.antisymm
    (hM_max ⟨hSM.trans AddSubgroup.subset_closure, h_closure_iso M hM_iso⟩ AddSubgroup.subset_closure)
    AddSubgroup.subset_closure
  have hM_mem_iff (z : A) : z ∈ Λ ↔ z ∈ M := Set.ext_iff.mp hM_eq z
  refine ⟨Λ, hM_eq.symm ▸ hSM, fun x ↦ ⟨fun hx y hy ↦ hM_iso x ((hM_mem_iff x).mp hx) y
    ((hM_mem_iff y).mp hy), fun hx ↦ ?_⟩⟩
  have h_ins : insert x M ∈ 𝒞 := ⟨hSM.trans (Set.subset_insert x M), fun a ha b hb ↦ by
    rcases ha with hax | ha <;> rcases hb with hbx | hb
    · rw [hax, hbx]; exact h_alt x
    · rw [hax]; exact hx b ((hM_mem_iff b).mpr hb)
    · rw [hbx]; exact (h_symm x a).mp (hx a ((hM_mem_iff a).mpr ha))
    · exact hM_iso a ha b hb⟩
  exact (hM_mem_iff x).mpr (hM_max h_ins (Set.subset_insert x M) (Set.mem_insert x M))

/-- For any Appell–Humbert datum `(B, χ)` on `L`, `B.riemannPhase` descends to an alternating,
bimultiplicative, non-degenerate pairing on `CarayolDualTorsion B`. -/
theorem carayolWeilPairing_props {χ : V → ℂ} [hB : New.IsAppellHumbert B χ] [New.IsPosRiemann B] :
    ∃ e : CarayolDualTorsion B → CarayolDualTorsion B → ℂˣ,
      (∀ x y : B.dualLattice, (e (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) : ℂ) =
        B.riemannPhase x y) ∧
      (∀ x y z, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y) ∧
      (∀ x, e x x = 1) ∧
      (∀ x, (∀ y, e x y = 1) → x = 0) := by
  have _ := hB
  let N : AddSubgroup B.dualLattice := (L.submoduleOf B.dualLattice).toAddSubgroup
  let e₀ (x y : B.dualLattice) : ℂˣ :=
    Units.mk0 (B.riemannPhase x y) (by simp [New.RealComplexForm.riemannPhase, exp_ne_zero])
  have he₀_sub (x y z : B.dualLattice) :
      e₀ (x - y) z = e₀ x z / e₀ y z ∧ e₀ z (x - y) = e₀ z x / e₀ z y := by
    refine ⟨Units.ext ?_, Units.ext ?_⟩ <;>
      simp [e₀, New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, mul_sub, exp_sub]
  have he₀_mem_left {x : B.dualLattice} (hx : x ∈ N) (y : B.dualLattice) : e₀ x y = 1 := by
    obtain ⟨k, hk⟩ := y.prop x.1 hx
    have h_swap : B.riemannForm (x : V) (y : V) = -k := by
      rw [New.riemannForm_swap, hk]
    apply Units.ext
    dsimp [e₀]
    rw [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h_swap, Complex.exp_eq_one_iff]
    exact ⟨-k, by push_cast; ring⟩
  have he₀_mem_right (x : B.dualLattice) {y : B.dualLattice} (hy : y ∈ N) : e₀ x y = 1 := by
    obtain ⟨k, hk⟩ := x.prop y.1 hy
    have hk' : B.riemannForm (x : V) (y : V) = k := hk
    apply Units.ext
    dsimp [e₀]
    rw [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, hk', Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  let e : CarayolDualTorsion B → CarayolDualTorsion B → ℂˣ :=
    Quotient.lift₂ (s₁ := QuotientAddGroup.leftRel N) (s₂ := QuotientAddGroup.leftRel N) e₀
      fun x₁ x₂ y₁ y₂ hx hy ↦ by
        have hx' : -x₁ + y₁ ∈ N := QuotientAddGroup.leftRel_apply.mp hx
        have hy' : -x₂ + y₂ ∈ N := QuotientAddGroup.leftRel_apply.mp hy
        have h₁ : e₀ (y₁ - x₁) x₂ = 1 := by simpa [neg_add_eq_sub] using he₀_mem_left hx' x₂
        have h₂ : e₀ y₁ (y₂ - x₂) = 1 := by simpa [neg_add_eq_sub] using he₀_mem_right y₁ hy'
        have hx_eq : e₀ x₁ x₂ = e₀ y₁ x₂ :=
          (eq_of_div_eq_one ((he₀_sub y₁ x₁ x₂).1.symm.trans h₁)).symm
        have hy_eq : e₀ y₁ x₂ = e₀ y₁ y₂ :=
          (eq_of_div_eq_one ((he₀_sub y₂ x₂ y₁).2.symm.trans h₂)).symm
        exact hx_eq.trans hy_eq
  refine ⟨e, fun x y ↦ rfl, fun x y z ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with | _ x =>
    induction y using QuotientAddGroup.induction_on with | _ y =>
    induction z using QuotientAddGroup.induction_on with | _ z =>
    exact he₀_sub x y z
  · induction x using QuotientAddGroup.induction_on with | _ x =>
    change e₀ x x = 1
    exact Units.ext (by simp [e₀, New.RealComplexForm.riemannPhase])
  · induction x using QuotientAddGroup.induction_on with | _ a =>
    rw [QuotientAddGroup.eq_zero_iff]
    refine (New.IsPosRiemann.isDualFamily (B := B)).mem_of_forall_eq_one a.1 fun b ↦ ?_
    have h1 : (e (QuotientAddGroup.mk a) (QuotientAddGroup.mk b) : ℂ) = 1 :=
      congrArg Units.val (hx (QuotientAddGroup.mk b))
    change (e₀ a b : ℂ) = 1 at h1
    simpa [e₀] using h1

/-- After scaling `B` by `r ^ 2` (`r ≥ 1`), the `r`-torsion in `CarayolDualTorsion (r ^ 2 • B)`
is isotropic and extends to a maximal isotropic Lagrangian subgroup `Λ`. -/
theorem exists_lagrangian_containing_torsion (h : New.ThetaTori.IsHermitianAction L B F β)
    (r : ℕ) (hr : 1 ≤ r) :
    let Br : New.ThetaTori.LatticeForm L := (r ^ 2) • B
    ∃ Λ : AddSubgroup (CarayolDualTorsion Br),
      (∀ t : CarayolDualTorsion Br, r • t = 0 → t ∈ Λ) ∧
      (∀ x : Br.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
        ∀ y : Br.dualLattice, QuotientAddGroup.mk y ∈ Λ → Br.riemannPhase x y = 1) := by
  intro Br
  have _ : IsDomain R ∧ Module.Finite ℤ R := ⟨inferInstance, inferInstance⟩
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have h_act : New.ThetaTori.IsHermitianAction L Br F β := h.nsmul hr2
  have : New.IsAppellHumbert Br h_act.multiplier := h_act.isAppellHumbert
  have : New.IsPosRiemann Br := New.isPosRiemann_of_re_pos h_act.pos
  obtain ⟨e, he_coe, he_sub, he_alt, -⟩ := carayolWeilPairing_props (B := Br) (χ := h_act.multiplier)
  let S : Set (CarayolDualTorsion Br) := {t | r • t = 0}
  have hS : IsChain (fun x y ↦ e x y = 1) S := by
    intro t₁ ht₁ t₂ ht₂ _
    left
    induction t₁ using QuotientAddGroup.induction_on with | _ x₁ =>
    induction t₂ using QuotientAddGroup.induction_on with | _ x₂ =>
    have hx₁ : r • (x₁ : V) ∈ L := by
      have h0 : (QuotientAddGroup.mk (r • x₁) : CarayolDualTorsion Br) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact ht₁
      rwa [QuotientAddGroup.eq_zero_iff] at h0
    have hx₂ : r • (x₂ : V) ∈ L := by
      have h0 : (QuotientAddGroup.mk (r • x₂) : CarayolDualTorsion Br) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact ht₂
      rwa [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h.riemannForm_integral _ hx₁ _ hx₂
    have h_rf : Br.riemannForm x₁.1 x₂.1 = n := by
      have h1 : B.riemannForm (r • x₁.1) (r • x₂.1) = (r : ℝ) ^ 2 * B.riemannForm x₁.1 x₂.1 := by
        simp only [← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul, sq]
        ring
      have h2 : Br.riemannForm x₁.1 x₂.1 = (r : ℝ) ^ 2 * B.riemannForm x₁.1 x₂.1 := by
        change ((r ^ 2) • B).riemannForm x₁.1 x₂.1 = _
        rw [map_nsmul]
        simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      linarith [hn]
    refine Units.ext ?_
    rw [he_coe x₁ x₂]
    simp [New.RealComplexForm.riemannPhase, h_rf, New.coe_fourierChar_eq_exp, ← zsmul_eq_mul']
  obtain ⟨Λ, hSΛ, hΛ⟩ := carayol_exists_lagrangian e he_sub he_alt S hS
  refine ⟨Λ, fun t ht ↦ hSΛ ht, fun x ↦ ?_⟩
  rw [hΛ]
  refine ⟨fun h1 y hy ↦ ?_, fun h2 z hz ↦ ?_⟩
  · simpa [he_coe] using congrArg Units.val (h1 _ hy)
  · induction z using QuotientAddGroup.induction_on with | _ y =>
    exact Units.ext (by simpa [he_coe] using h2 y hz)

/-- The preimage lattice `L_Λ = lagrangianLattice B Λ` of a maximal isotropic subgroup `Λ` is a
full-rank lattice containing `L` and equal to its own dual lattice for `B`. -/
theorem lagrangianLattice_isFullRank_and_selfDual (h : New.ThetaTori.IsHermitianAction L B F β)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1) :
    L ≤ lagrangianLattice B Λ ∧
    New.IsFullRankLattice (lagrangianLattice B Λ) ∧
    B.dualLattice (L := lagrangianLattice B Λ) = lagrangianLattice B Λ := by
  have _ : IsDomain R ∧ Module.Finite ℤ R := ⟨inferInstance, inferInstance⟩
  have := h.isAppellHumbert
  have := New.isPosRiemann_of_re_pos h.pos
  have h_le : L ≤ lagrangianLattice B Λ := fun l hl ↦ mem_lagrangianLattice_iff.mpr
    ⟨h.isAppellHumbert.le_dualLattice hl, by
      have h0 : (QuotientAddGroup.mk (⟨l, h.isAppellHumbert.le_dualLattice hl⟩ : B.dualLattice) :
          CarayolDualTorsion B) = 0 := by rw [QuotientAddGroup.eq_zero_iff]; exact hl
      exact h0 ▸ Λ.zero_mem⟩
  have h_le_dual : lagrangianLattice B Λ ≤ B.dualLattice := fun v hv ↦
    (mem_lagrangianLattice_iff.mp hv).1
  have : DiscreteTopology (lagrangianLattice B Λ) := by
    have : DiscreteTopology B.dualLattice :=
      (New.IsAppellHumbert.isFullRankLattice_dualLattice (B := B)).toDiscreteTopology
    exact DiscreteTopology.of_continuous_injective
      (continuous_inclusion h_le_dual) (Submodule.inclusion_injective h_le_dual)
  have : IsZLattice ℝ (lagrangianLattice B Λ) :=
    { span_top := eq_top_mono (Submodule.span_mono h_le) (IsZLattice.span_top (K := ℝ) (L := L)) }
  refine ⟨h_le, inferInstance, le_antisymm ?_ ?_⟩
  · intro u hu
    have hu_dual : u ∈ B.dualLattice := fun l hl ↦ hu l (h_le hl)
    refine mem_lagrangianLattice_iff.mpr ⟨hu_dual, (hΛ ⟨u, hu_dual⟩).mpr fun y hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := hu y.1 (mem_lagrangianLattice_iff.mpr ⟨y.prop, hy⟩)
    simp [New.RealComplexForm.riemannPhase, hn, New.coe_fourierChar_eq_exp, ← zsmul_eq_mul']
  · intro u hu v hv
    obtain ⟨hu_dual, hux⟩ := mem_lagrangianLattice_iff.mp hu
    obtain ⟨hv_dual, hvy⟩ := mem_lagrangianLattice_iff.mp hv
    have h1 := (hΛ ⟨u, hu_dual⟩).mp hux ⟨v, hv_dual⟩ hvy
    simp only [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, Complex.ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero ?_)⟩
    linear_combination hn

/-- For a maximal isotropic Lagrangian `Λ` whose preimage `L_Λ` is preserved by `F β`, the theta
space of `(B, h.multiplier)` on `L_Λ` is **1-dimensional** over `ℂ` (unique nonzero Lagrangian
theta function `θ₀` up to scalar). -/
theorem exists_unique_lagrangianTheta (h : New.ThetaTori.IsHermitianAction L B F β)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    (hβ_stab : ∀ l ∈ lagrangianLattice B Λ, F β l ∈ lagrangianLattice B Λ) :
    haveI : New.IsFullRankLattice (lagrangianLattice B Λ) :=
      (lagrangianLattice_isFullRank_and_selfDual h hΛ).2.1
    Module.finrank ℂ (B.thetaSpace (L := lagrangianLattice B Λ) h.multiplier) = 1 ∧
    ∃ θ₀ : V → ℂ, θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) h.multiplier ∧ θ₀ ≠ 0 := by
  obtain ⟨-, hL'_full, hL'_self⟩ := lagrangianLattice_isFullRank_and_selfDual h hΛ
  let L' := lagrangianLattice B Λ
  let B' : New.ThetaTori.LatticeForm L' := B
  have : New.IsFullRankLattice L' := hL'_full
  have hB' : New.IsAppellHumbert B' h.multiplier :=
    New.ThetaTori.isAppellHumbert_canonicalMultiplier (L := L') h.riemannForm_apply_beta_eq_sub
      (fun u w ↦ by rw [h.conj_symm u w, Complex.conj_re]) fun l hl m hm ↦ by
        have hFl : F β l ∈ B'.dualLattice := hL'_self.symm ▸ hβ_stab l hl
        exact hFl m hm
  have hp' : New.IsPosRiemann B' := New.isPosRiemann_of_re_pos (B := B') h.pos
  have hsq := hB'.finrank_thetaSpace_sq
  rw [show B'.dualLattice = L' from hL'_self, AddSubgroup.relIndex_self] at hsq
  exact ⟨by nlinarith, hB'.exists_mem_thetaSpace_ne_zero⟩

/-- The canonical theta translates `carayolThetaCoord h θ₀ t` (`t ∈ CarayolDualTorsion B`) lie in
`B.thetaSpace h.multiplier` and span `B.thetaSpace h.multiplier` over `ℂ`. -/
theorem carayolThetaCoord_mem_and_span (h : New.ThetaTori.IsHermitianAction L B F β)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ} (hθ₀_mem : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) h.multiplier)
    (hθ₀_ne : θ₀ ≠ 0) :
    (∀ t : CarayolDualTorsion B, carayolThetaCoord h θ₀ t ∈ B.thetaSpace h.multiplier) ∧
    Submodule.span ℂ (Set.range (carayolThetaCoord h θ₀)) = B.thetaSpace h.multiplier := by
  have := h.isAppellHumbert
  have := New.isPosRiemann_of_re_pos h.pos
  have h_le : L ≤ lagrangianLattice B Λ := (lagrangianLattice_isFullRank_and_selfDual h hΛ).1
  have hθ₀_L : θ₀ ∈ B.thetaSpace h.multiplier :=
    ⟨New.differentiable_of_mem_thetaSpace hθ₀_mem,
      fun l hl z ↦ New.apply_add_of_mem_thetaSpace hθ₀_mem (h_le hl) z⟩
  have h_mem (t : CarayolDualTorsion B) : carayolThetaCoord h θ₀ t ∈ B.thetaSpace h.multiplier :=
    Submodule.smul_mem _ _ (h.isAppellHumbert.thetaShift_mem_of_mem_dualLattice t.out.prop hθ₀_L)
  refine ⟨h_mem, le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr h_mem)) ?_⟩
  refine h.isAppellHumbert.thetaSpace_le_of_thetaShift_mem hθ₀_L hθ₀_ne _ fun a ha ↦ ?_
  let t : CarayolDualTorsion B := QuotientAddGroup.mk ⟨a, ha⟩
  obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add (L.submoduleOf B.dualLattice).toAddSubgroup
    ⟨a, ha⟩
  have ha_eq : a = (t.out : V) + -(l.1 : V) := by
    have h1 : (t.out : V) = a + (l.1 : V) := congrArg (fun x : B.dualLattice ↦ (x : V)) hl
    rw [h1, add_neg_cancel_right]
  have hl_mem : -(l.1 : V) ∈ L := L.neg_mem l.2
  rw [ha_eq, h.isAppellHumbert.thetaShift_add_eq_smul_of_mem hθ₀_L (t.out : V) hl_mem]
  have h_shift_eq : B.thetaShift (t.out : V) θ₀ =
      h.multiplier (t.out : V) • carayolThetaCoord h θ₀ t := by
    simp [carayolThetaCoord, New.ThetaTori.normalizedShift, New.ThetaTori.canonicalMultiplier,
      smul_smul]
  rw [h_shift_eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))

/-- **Basepoint-freeness**: for `r ≥ 2`, the canonical theta coordinates `carayolThetaCoord` on
`r² • B` have NO common zero on `V`. -/
theorem carayolThetaCoord_basepoint_free (h : New.ThetaTori.IsHermitianAction L B F β)
    {r : ℕ} (hr : 2 ≤ r)
    {Λ : AddSubgroup (CarayolDualTorsion ((r ^ 2) • B))}
    (hΛ : ∀ x : ((r ^ 2) • B).dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : ((r ^ 2) • B).dualLattice, QuotientAddGroup.mk y ∈ Λ →
        ((r ^ 2) • B).riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀_mem : θ₀ ∈ ((r ^ 2) • B).thetaSpace (L := lagrangianLattice ((r ^ 2) • B) Λ)
        (h.nsmul (m := r ^ 2) (by positivity)).multiplier)
    (hθ₀_ne : θ₀ ≠ 0) (z : V) :
    ∃ t : CarayolDualTorsion ((r ^ 2) • B),
      carayolThetaCoord (h.nsmul (m := r ^ 2) (by positivity)) θ₀ t z ≠ 0 := by
  have := h.isAppellHumbert
  have := New.isPosRiemann_of_re_pos h.pos
  have hr2_pos : r ^ 2 ≠ 0 := by positivity
  let h' := h.nsmul (m := r ^ 2) hr2_pos
  have hr2_gt : 1 < r ^ 2 := by nlinarith
  obtain ⟨f, hf_mem, hf_ne⟩ :=
    h.isAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero z (r ^ 2) hr2_gt
  have h_mult : h'.multiplier = h.multiplier ^ (r ^ 2) := by
    ext x
    simp [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier,
      ← Complex.exp_natCast_mul, mul_left_comm, mul_assoc]
  have hf_span : f ∈ Submodule.span ℂ (Set.range (carayolThetaCoord h' θ₀)) := by
    rw [(carayolThetaCoord_mem_and_span h' hΛ hθ₀_mem hθ₀_ne).2, h_mult]; exact hf_mem
  by_contra! h_zero
  have hf_zero : f z = 0 := Submodule.span_induction (fun g ⟨t, ht⟩ ↦ ht ▸ h_zero t) rfl
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hf_span
  exact hf_ne hf_zero

end LagrangianTheorems

end Lib.HilbertGalois.Carayol
