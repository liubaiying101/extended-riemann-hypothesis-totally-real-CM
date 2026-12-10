module

public import Lib.General.Geometry.ProjectiveSpace
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
import Lib.HilbertGalois.Carayol.CarayolQuatRiemann
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-! Pointwise operator Riemann relation `carayol_op_riemann_at_pt` on Carayol theta coordinates. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_dual_relIndex_eq {V J : Type} [New.FinComplexSpace V] [AddCommGroup J]
    {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L} (r : ℕ)
    (eT : CarayolDualTorsion B ≃+ J) :
    (carayolRTorsionLattice L r).toAddSubgroup.relIndex B.dualLattice.toAddSubgroup =
      (nsmulAddMonoidHom r : J →+ J).ker.index := by
  let Q : AddSubgroup B.dualLattice := (L.submoduleOf B.dualLattice).toAddSubgroup
  let φ : B.dualLattice →+ J := eT.toAddMonoidHom.comp (QuotientAddGroup.mk' Q)
  have hφ_surj : Function.Surjective φ :=
    eT.surjective.comp (QuotientAddGroup.mk'_surjective Q)
  have hsub : (carayolRTorsionLattice L r).toAddSubgroup.addSubgroupOf B.dualLattice.toAddSubgroup =
      (nsmulAddMonoidHom r : J →+ J).ker.comap φ := by
    ext ⟨x, hx⟩
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, AddMonoidHom.mem_ker,
      nsmulAddMonoidHom_apply, φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      ← map_nsmul, AddEquiv.coe_toAddMonoidHom]
    change r • x ∈ L ↔ eT (r • QuotientAddGroup.mk ⟨x, hx⟩ : CarayolDualTorsion B) = 0
    rw [← QuotientAddGroup.mk_nsmul, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    rfl
  rw [AddSubgroup.relIndex, hsub, AddSubgroup.index_comap_of_surjective _ hφ_surj]

private lemma carayol_P0_theta_zero_ne {V R_cm J : Type} [New.FinComplexSpace V] [CommRing R_cm]
    [StarRing R_cm] [IsDomain R_cm] [Module.Finite ℤ R_cm] [AddCommGroup J]
    {L : Submodule ℤ V} [New.IsFullRankLattice L] {B : New.ThetaTori.LatticeForm L}
    {Fcm : R_cm →+* V →L[ℂ] V} {β : R_cm} (hact : New.ThetaTori.IsHermitianAction L B Fcm β)
    [Fintype (CarayolDualTorsion B)] (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    (eT : CarayolDualTorsion B ≃+ J) {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
        (carayolRescaledAction hact hodd).multiplier ∧ θ₀ ≠ 0)
    {pt0 : V} (hpt0 : pt0 ∈ L) {M : Scheme} {P0 : New.LineBundle M J}
    {η : Spec (CommRingCat.of ℂ) ⟶ M}
    (hcoords0 : P0.IsHomogeneousCoords η (fun t ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) pt0))
    {i : J} (hi : New.LandsIn η (P0.opens i)) :
    carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm i) 0 ≠ 0 := by
  let h₁ := carayolRescaledAction hact hodd
  have hθ_mem := (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).1
  let c : ℂ := h₁.multiplier pt0 * Complex.exp (B pt0 0 + B pt0 pt0 / 2)
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hshift :
      carayolThetaCoord h₁ θ₀ (eT.symm i) pt0 = c * carayolThetaCoord h₁ θ₀ (eT.symm i) 0 := by
    simpa [c, zero_add] using (hθ_mem (eT.symm i)).2 pt0 hpt0 0
  have h_ne : carayolThetaCoord h₁ θ₀ (eT.symm i) pt0 ≠ 0 :=
    ((hcoords0.landsIn_iff_isUnit i).mp hi).ne_zero
  intro h0
  rw [h0, mul_zero] at hshift
  exact h_ne hshift

private lemma carayol_P0_transition_eq {V R_cm J : Type} [New.FinComplexSpace V] [CommRing R_cm]
    [StarRing R_cm] [IsDomain R_cm] [Module.Finite ℤ R_cm] [AddCommGroup J]
    {L : Submodule ℤ V} [New.IsFullRankLattice L] {B : New.ThetaTori.LatticeForm L}
    {Fcm : R_cm →+* V →L[ℂ] V} {β : R_cm} (hact : New.ThetaTori.IsHermitianAction L B Fcm β)
    [Fintype (CarayolDualTorsion B)] (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    (eT : CarayolDualTorsion B ≃+ J) {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
        (carayolRescaledAction hact hodd).multiplier ∧ θ₀ ≠ 0)
    {pt0 : V} (hpt0 : pt0 ∈ L) {M : Scheme} {P0 : New.LineBundle M J}
    {η : Spec (CommRingCat.of ℂ) ⟶ M}
    (hcoords0 : P0.IsHomogeneousCoords η (fun t ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) pt0))
    {i : J} (hi : New.LandsIn η (P0.opens i)) (j : J) :
    P0.transition i j (CommRingCat.of ℂ) η =
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm j) 0 /
        carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm i) 0 := by
  let h₁ := carayolRescaledAction hact hodd
  have hθ_mem := (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).1
  let c : ℂ := h₁.multiplier pt0 * Complex.exp (B pt0 0 + B pt0 pt0 / 2)
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hshift (t : J) :
      carayolThetaCoord h₁ θ₀ (eT.symm t) pt0 = c * carayolThetaCoord h₁ θ₀ (eT.symm t) 0 := by
    simpa [c, zero_add] using (hθ_mem (eT.symm t)).2 pt0 hpt0 0
  have h_unit : IsUnit (carayolThetaCoord h₁ θ₀ (eT.symm i) pt0) :=
    (hcoords0.landsIn_iff_isUnit i).mp hi
  have h_trans := hcoords0.transition_eq_mul_inverse h_unit j
  rw [Ring.inverse_eq_inv', ← div_eq_mul_inv, hshift i, hshift j] at h_trans
  exact h_trans.trans (mul_div_mul_left _ _ hc_ne)

private lemma carayol_pel_alg {A₀ A₁ B₀ B₁ P_qK P_p S_rhs cJ sq : ℂ}
    (h0 : A₀ ≠ 0) (h1 : A₁ ≠ 0) (hc : cJ ≠ 0)
    (hr : cJ * ((A₁ * A₀) * P_qK) * P_p = sq * S_rhs) :
    (B₀ / A₀ * (B₁ / A₁)) * (cJ⁻¹ * sq) * S_rhs = (B₀ * B₁ * P_qK) * P_p := by
  calc (B₀ / A₀ * (B₁ / A₁)) * (cJ⁻¹ * sq) * S_rhs
      = (sq * S_rhs) * (B₀ * B₁ / (cJ * A₀ * A₁)) := by ring
    _ = (cJ * ((A₁ * A₀) * P_qK) * P_p) * (B₀ * B₁ / (cJ * A₀ * A₁)) := by rw [hr]
    _ = (B₀ * B₁ * P_qK) * P_p := by field_simp [h0, h1, hc]

lemma carayol_tau_sec_val {R_sub : Type} [CommRing R_sub] {M : Scheme}
    (π : M ⟶ Spec (CommRingCat.of R_sub)) {N_card : ℕ} (hT : IsUnit (N_card : R_sub))
    {emb : CommRingCat.of R_sub ⟶ CommRingCat.of ℂ} {η : Spec (CommRingCat.of ℂ) ⟶ M}
    (hη_over : η ≫ π = Spec.map emb) (idx_sqrt : ℕ) :
    New.PointFn.ofSection
        ((↑(hT.map ((Scheme.ΓSpecIso (CommRingCat.of R_sub)).inv ≫ π.appTop).hom).unit⁻¹ : Γ(M, ⊤)) *
          (idx_sqrt : Γ(M, ⊤)))
        (CommRingCat.of ℂ) η = (N_card : ℂ)⁻¹ * (idx_sqrt : ℂ) := by
  let u_inv : Γ(M, ⊤) :=
    ↑(hT.map ((Scheme.ΓSpecIso (CommRingCat.of R_sub)).inv ≫ π.appTop).hom).unit⁻¹
  have hunit : New.PointFn.evalSection η New.landsIn_top
      (π.appTop ((Scheme.ΓSpecIso (CommRingCat.of R_sub)).inv (N_card : R_sub))) =
      (N_card : ℂ) := by
    rw [← New.PointFn.ofSection_eq New.landsIn_top, New.PointFn.ofSection_appTop, hη_over,
      New.PointFn.ofSection_ΓSpecIso_inv]
    simp
  have h1 : u_inv * π.appTop ((Scheme.ΓSpecIso (CommRingCat.of R_sub)).inv (N_card : R_sub)) = 1 := by
    simp [u_inv, CommRingCat.hom_comp]
  have h2 := congrArg (New.PointFn.evalSection η New.landsIn_top) h1
  rw [map_mul, hunit, map_one] at h2
  have h_eq1 := eq_inv_of_mul_eq_one_left h2
  have h_eq2 : New.PointFn.evalSection η New.landsIn_top (idx_sqrt : Γ(M, ⊤)) = (idx_sqrt : ℂ) :=
    map_natCast _ _
  rw [New.PointFn.ofSection_eq New.landsIn_top, map_mul]
  exact congrArg₂ (· * ·) h_eq1 h_eq2

private lemma carayol_op_dual_mem {V R_cm : Type} [New.FinComplexSpace V] [CommRing R_cm]
    [StarRing R_cm] {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L}
    {Fcm : R_cm →+* V →L[ℂ] V} {β : R_cm} (hact : New.ThetaTori.IsHermitianAction L B Fcm β)
    (T Tadj : V →L[ℂ] V) (hT_L : ∀ l ∈ L, T l ∈ L ∧ Tadj l ∈ L)
    (h_adj : ∀ u v, B (T u) v = B u (Tadj v)) (x : B.dualLattice) :
    T x.1 ∈ B.dualLattice ∧ Tadj x.1 ∈ B.dualLattice := by
  have hadj1 (u v : V) : B.riemannForm (T u) v = B.riemannForm u (Tadj v) := by
    have h1 : B v (T u) = star (B (T u) v) := hact.conj_symm _ _
    have h2 : B (Tadj v) u = star (B u (Tadj v)) := hact.conj_symm _ _
    simp only [New.riemannForm_def, h1, h2, h_adj]
  have hadj2 (u v : V) : B.riemannForm (Tadj u) v = B.riemannForm u (T v) := by
    have h1 : B (Tadj u) v = star (B v (Tadj u)) := hact.conj_symm _ _
    have h2 : B u (T v) = star (B (T v) u) := hact.conj_symm _ _
    simp only [New.riemannForm_def, h1, h2, h_adj]
  exact ⟨fun l hl ↦ by obtain ⟨m, hm⟩ := x.2 _ (hT_L l hl).2; exact ⟨m, (hadj1 x.1 l).trans hm⟩,
    fun l hl ↦ by obtain ⟨m, hm⟩ := x.2 _ (hT_L l hl).1; exact ⟨m, (hadj2 x.1 l).trans hm⟩⟩

def carayolDoubledOp {V : Type} [New.FinComplexSpace V] {K : Type}
    (p q : K → (V →L[ℂ] V) × (V →L[ℂ] V)) : K ⊕ K → (V →L[ℂ] V) × (V →L[ℂ] V) :=
  Sum.elim (fun l ↦ (0, (q l).2)) p

lemma carayol_op_riemann_at_pt {V R_cm J K : Type} [New.FinComplexSpace V]
    [CommRing R_cm] [StarRing R_cm] [IsDomain R_cm] [Module.Finite ℤ R_cm]
    [AddCommGroup J] [Fintype J] [Fintype K]
    {L : Submodule ℤ V} [New.IsFullRankLattice L] {B : New.ThetaTori.LatticeForm L}
    {Fcm : R_cm →+* V →L[ℂ] V} {β : R_cm} (hact : New.ThetaTori.IsHermitianAction L B Fcm β)
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) (eT : CarayolDualTorsion B ≃+ J)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {r : ℕ} (hr : 2 ≤ r) (hL₀ : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
        (carayolRescaledAction hact hodd).multiplier ∧ θ₀ ≠ 0)
    {pt0 : V} (hpt0 : pt0 ∈ L) {M : Scheme} {P0 : New.LineBundle M J}
    {η : Spec (CommRingCat.of ℂ) ⟶ M}
    (hcoords0 : P0.IsHomogeneousCoords η (fun t ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) pt0))
    (p q : Bool ⊕ K → (V →L[ℂ] V) × (V →L[ℂ] V))
    (pAdj qAdj : Bool ⊕ K → V →L[ℂ] V)
    (hpL : ∀ l, ∀ x ∈ L, (p l).1 x ∈ L ∧ pAdj l x ∈ L)
    (hqL : ∀ l, ∀ x ∈ L, (q l).1 x ∈ L ∧ qAdj l x ∈ L)
    (hp_adj : ∀ l u v, B ((p l).1 u) v = B u (pAdj l v))
    (hq_adj : ∀ l u v, B ((q l).1 u) v = B u (qAdj l v))
    (hp_comm : ∀ l u, (p l).1 (Fcm (carayolRescaledBeta B β) u) =
      Fcm (carayolRescaledBeta B β) ((p l).1 u))
    (hq_comm : ∀ l u, (q l).1 (Fcm (carayolRescaledBeta B β) u) =
      Fcm (carayolRescaledBeta B β) ((q l).1 u))
    (hp_sum : (∀ u, ∑ l, pAdj l ((p l).1 u) = r • u) ∧ ∀ u, ∑ l, pAdj l ((p l).2 u) = 0)
    (hq_sum : (∀ u, ∑ l, qAdj l ((q l).1 u) = r • u) ∧ ∀ u, ∑ l, qAdj l ((q l).2 u) = 0)
    (hq_inl : ∀ l : Bool, q (.inl l) = (ContinuousLinearMap.id ℂ V, 0))
    {φp φq φpAdj φqAdj : Bool ⊕ K → J →+ J}
    (hφp : ∀ l (x : B.dualLattice) (hx : (p l).1 x.1 ∈ B.dualLattice),
      eT (QuotientAddGroup.mk ⟨(p l).1 x.1, hx⟩) = φp l (eT (QuotientAddGroup.mk x)))
    (hφq : ∀ l (x : B.dualLattice) (hx : (q l).1 x.1 ∈ B.dualLattice),
      eT (QuotientAddGroup.mk ⟨(q l).1 x.1, hx⟩) = φq l (eT (QuotientAddGroup.mk x)))
    (hφpAdj : ∀ l (x : B.dualLattice) (hx : pAdj l x.1 ∈ B.dualLattice),
      eT (QuotientAddGroup.mk ⟨pAdj l x.1, hx⟩) = φpAdj l (eT (QuotientAddGroup.mk x)))
    (hφqAdj : ∀ l (x : B.dualLattice) (hx : qAdj l x.1 ∈ B.dualLattice),
      eT (QuotientAddGroup.mk ⟨qAdj l x.1, hx⟩) = φqAdj l (eT (QuotientAddGroup.mk x)))
    (hφq_inl : ∀ l : Bool, φqAdj (.inl l) = AddMonoidHom.id J)
    (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → J) (o : J)
    (hi_o : New.LandsIn η (P0.opens o))
    (hi_sub : New.LandsIn η (P0.opens (∑ l, φpAdj l (μ (.inr l)) -
      ∑ l : K, φqAdj (.inr l) (μ (.inl (.inr l))) - o)))
    (hc_card : (Nat.card J : ℂ) ≠ 0) (y z : V) :
    let k_idx : J := ∑ l, φpAdj l (μ (.inr l)) - ∑ l : K, φqAdj (.inr l) (μ (.inl (.inr l)))
    let ν : Bool ⊕ K → J := Sum.elim (fun x ↦ cond x (k_idx - o) o) (μ ∘ .inl ∘ .inr)
    let μ' (s : J) : (Bool ⊕ K) ⊕ (Bool ⊕ K) → J :=
      Sum.elim (fun l ↦ μ (.inr l) - φp l s) fun l ↦ ν l + φq l s
    let h₁ := carayolRescaledAction hact hodd
    ((P0.mul P0).transition (o, k_idx - o) (μ (.inl (.inl true)), μ (.inl (.inl false)))
        (CommRingCat.of ℂ) η *
      ((Nat.card J : ℂ)⁻¹ * (((nsmulAddMonoidHom r : J →+ J).ker.index).sqrt : ℂ))) *
      ∑ s : J, (∏ l, carayolThetaCoord h₁ θ₀ (eT.symm (μ' s l))
        ((carayolDoubledOp q p l).1 z + (carayolDoubledOp q p l).2 y)) =
    ∏ l, carayolThetaCoord h₁ θ₀ (eT.symm (μ l))
      ((carayolDoubledOp p q l).1 z + (carayolDoubledOp p q l).2 y) := by
  classical
  let _ : Fintype (CarayolDualTorsion B) := Fintype.ofEquiv J eT.symm
  let k_idx : J := ∑ l, φpAdj l (μ (.inr l)) - ∑ l : K, φqAdj (.inr l) (μ (.inl (.inr l)))
  let ν : Bool ⊕ K → J := Sum.elim (fun x ↦ cond x (k_idx - o) o) (μ ∘ .inl ∘ .inr)
  let μ' (s : J) : (Bool ⊕ K) ⊕ (Bool ⊕ K) → J :=
    Sum.elim (fun l ↦ μ (.inr l) - φp l s) fun l ↦ ν l + φq l s
  let h₁ := carayolRescaledAction hact hodd
  let θ (t : J) (w : V) : ℂ := carayolThetaCoord h₁ θ₀ (eT.symm t) w
  have hpD (l : Bool ⊕ K) (x : B.dualLattice) :=
    carayol_op_dual_mem hact (p l).1 (pAdj l) (hpL l) (hp_adj l) x
  have hqD (l : Bool ⊕ K) (x : B.dualLattice) :=
    carayol_op_dual_mem hact (q l).1 (qAdj l) (hqL l) (hq_adj l) x
  have heT_op {T : V →L[ℂ] V} (hT_L : ∀ x ∈ L, T x ∈ L) (hT_D : ∀ x ∈ B.dualLattice, T x ∈ B.dualLattice)
      {φT : J →+ J} (hφ : ∀ (x : B.dualLattice) (hx : T x.1 ∈ B.dualLattice),
        eT (QuotientAddGroup.mk ⟨T x.1, hx⟩) = φT (eT (QuotientAddGroup.mk x))) (t : J) :
      carayolOpDualSmul T hT_L hT_D (eT.symm t) = eT.symm (φT t) := by
    apply eT.injective; rw [AddEquiv.apply_symm_apply]
    let x := (eT.symm t).out
    have hmk : QuotientAddGroup.mk x = eT.symm t := QuotientAddGroup.out_eq' _
    rw [← hmk]; exact (hφ x _).trans (by rw [hmk, AddEquiv.apply_symm_apply])
  have hμ_eq :
      ∑ l, carayolOpDualSmul (pAdj l) (fun x hx ↦ (hpL l x hx).2) (fun x hx ↦ (hpD l ⟨x, hx⟩).2)
        (eT.symm (μ (.inr l))) =
      ∑ l, carayolOpDualSmul (qAdj l) (fun x hx ↦ (hqL l x hx).2) (fun x hx ↦ (hqD l ⟨x, hx⟩).2)
        (eT.symm (ν l)) := by
    apply eT.injective; simp only [map_sum]
    have hs1 : (∑ l, eT (carayolOpDualSmul (pAdj l) (fun x hx ↦ (hpL l x hx).2)
          (fun x hx ↦ (hpD l ⟨x, hx⟩).2) (eT.symm (μ (.inr l))))) =
        ∑ l, φpAdj l (μ (.inr l)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [heT_op (fun x hx ↦ (hpL l x hx).2) (fun x hx ↦ (hpD l ⟨x, hx⟩).2) (hφpAdj l),
          AddEquiv.apply_symm_apply]
    have hs2 : (∑ l, eT (carayolOpDualSmul (qAdj l) (fun x hx ↦ (hqL l x hx).2)
          (fun x hx ↦ (hqD l ⟨x, hx⟩).2) (eT.symm (ν l)))) =
        ∑ l, φqAdj l (ν l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [heT_op (fun x hx ↦ (hqL l x hx).2) (fun x hx ↦ (hqD l ⟨x, hx⟩).2) (hφqAdj l),
          AddEquiv.apply_symm_apply]
    rw [hs1, hs2]
    conv_rhs =>
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [ν, Sum.elim_inl, Sum.elim_inr, hφq_inl, AddMonoidHom.id_apply, Bool.cond_true,
        Bool.cond_false, Function.comp_apply, k_idx]
    abel
  have h_riem := carayol_op_riemann_relation hact hodd hΛ hθ₀.1 hr hL₀ hpL hqL hp_adj hq_adj
    hp_comm hq_comm hp_sum hq_sum (fun l x hx ↦ hpD l ⟨x, hx⟩) (fun l x hx ↦ hqD l ⟨x, hx⟩)
    rfl hμ_eq.symm y z
  have hsqrt : ((carayolRTorsionLattice L r).toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt =
      ((nsmulAddMonoidHom r : J →+ J).ker.index).sqrt :=
    congrArg Nat.sqrt (carayol_dual_relIndex_eq r eT)
  have h_card : (Fintype.card (CarayolDualTorsion B) : ℂ) = (Nat.card J : ℂ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eT.toEquiv]
  rw [h_card, hsqrt] at h_riem
  have h_term (s : CarayolDualTorsion B) :
      carayolOpThetaProduct h₁ θ₀ p (fun l ↦ eT.symm (μ (.inr l)) -
          carayolOpDualSmul (p l).1 (fun x hx ↦ (hpL l x hx).1)
            (fun x hx ↦ (hpD l ⟨x, hx⟩).1) s) y 0 *
        carayolOpThetaProduct h₁ θ₀ q (fun l ↦ eT.symm (ν l) +
          carayolOpDualSmul (q l).1 (fun x hx ↦ (hqL l x hx).1)
            (fun x hx ↦ (hqD l ⟨x, hx⟩).1) s) y z =
      ∏ l, θ (μ' (eT s) l) ((carayolDoubledOp q p l).1 z + (carayolDoubledOp q p l).2 y) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hp_eq : eT.symm (μ (.inr l)) -
          carayolOpDualSmul (p l).1 (fun x hx ↦ (hpL l x hx).1)
            (fun x hx ↦ (hpD l ⟨x, hx⟩).1) s = eT.symm (μ (.inr l) - φp l (eT s)) := by
        have hs : s = eT.symm (eT s) := (eT.symm_apply_apply s).symm
        conv_lhs => rw [hs]
        rw [heT_op (fun x hx ↦ (hpL l x hx).1) (fun x hx ↦ (hpD l ⟨x, hx⟩).1) (hφp l),
          ← map_sub]
      simp [θ, μ', carayolDoubledOp, hp_eq]
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hq_eq : eT.symm (ν l) +
          carayolOpDualSmul (q l).1 (fun x hx ↦ (hqL l x hx).1)
            (fun x hx ↦ (hqD l ⟨x, hx⟩).1) s = eT.symm (ν l + φq l (eT s)) := by
        have hs : s = eT.symm (eT s) := (eT.symm_apply_apply s).symm
        conv_lhs => rw [hs]
        rw [heT_op (fun x hx ↦ (hqL l x hx).1) (fun x hx ↦ (hqD l ⟨x, hx⟩).1) (hφq l),
          ← map_add]
      simp [θ, μ', carayolDoubledOp, hq_eq]
  have h_rhs :
      (∑ s : CarayolDualTorsion B,
        carayolOpThetaProduct h₁ θ₀ p (fun l ↦ eT.symm (μ (.inr l)) -
          carayolOpDualSmul (p l).1 (fun x hx ↦ (hpL l x hx).1)
            (fun x hx ↦ (hpD l ⟨x, hx⟩).1) s) y 0 *
        carayolOpThetaProduct h₁ θ₀ q (fun l ↦ eT.symm (ν l) +
          carayolOpDualSmul (q l).1 (fun x hx ↦ (hqL l x hx).1)
            (fun x hx ↦ (hqD l ⟨x, hx⟩).1) s) y z) =
      ∑ s : J, (∏ l, θ (μ' s l) ((carayolDoubledOp q p l).1 z + (carayolDoubledOp q p l).2 y)) := by
    let G_rhs : J → ℂ := fun t ↦
      ∏ l, θ (μ' t l) ((carayolDoubledOp q p l).1 z + (carayolDoubledOp q p l).2 y)
    have h_eq :
        (∑ s : CarayolDualTorsion B,
          carayolOpThetaProduct h₁ θ₀ p (fun l ↦ eT.symm (μ (.inr l)) -
            carayolOpDualSmul (p l).1 (fun x hx ↦ (hpL l x hx).1)
              (fun x hx ↦ (hpD l ⟨x, hx⟩).1) s) y 0 *
          carayolOpThetaProduct h₁ θ₀ q (fun l ↦ eT.symm (ν l) +
            carayolOpDualSmul (q l).1 (fun x hx ↦ (hqL l x hx).1)
              (fun x hx ↦ (hqD l ⟨x, hx⟩).1) s) y z) =
        ∑ s : CarayolDualTorsion B, G_rhs (eT s) :=
      Finset.sum_congr rfl fun s _ ↦ h_term s
    exact h_eq.trans (eT.toEquiv.sum_comp G_rhs)
  have h_lhs_q : carayolOpThetaProduct h₁ θ₀ q (fun l ↦ eT.symm (ν l)) y 0 =
      (θ (k_idx - o) 0 * θ o 0) * ∏ l : K, θ (μ (.inl (.inr l))) ((q (.inr l)).2 y) := by
    simp only [carayolOpThetaProduct, Fintype.prod_sum_type, Fintype.prod_bool, hq_inl, ν,
      Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, map_zero, zero_apply, zero_add]
    rfl
  have h_prod_rhs :
      (θ (μ (.inl (.inl true))) 0 * θ (μ (.inl (.inl false))) 0 *
        ∏ l : K, θ (μ (.inl (.inr l))) ((q (.inr l)).2 y)) *
        carayolOpThetaProduct h₁ θ₀ p (fun l ↦ eT.symm (μ (.inr l))) y z =
      ∏ l, θ (μ l) ((carayolDoubledOp p q l).1 z + (carayolDoubledOp p q l).2 y) := by
    simp only [carayolOpThetaProduct, Fintype.prod_sum_type, Fintype.prod_bool, hq_inl,
      carayolDoubledOp, Sum.elim_inl, Sum.elim_inr, zero_apply, zero_add]
    rfl
  rw [h_rhs, h_lhs_q] at h_riem
  have h0_ne : θ o 0 ≠ 0 := carayol_P0_theta_zero_ne hact hodd eT hΛ hθ₀ hpt0 hcoords0 hi_o
  have h1_ne : θ (k_idx - o) 0 ≠ 0 := carayol_P0_theta_zero_ne hact hodd eT hΛ hθ₀ hpt0 hcoords0 hi_sub
  have h_tr0 : P0.transition o (μ (.inl (.inl true))) (CommRingCat.of ℂ) η =
      θ (μ (.inl (.inl true))) 0 / θ o 0 :=
    carayol_P0_transition_eq hact hodd eT hΛ hθ₀ hpt0 hcoords0 hi_o _
  have h_tr1 : P0.transition (k_idx - o) (μ (.inl (.inl false))) (CommRingCat.of ℂ) η =
      θ (μ (.inl (.inl false))) 0 / θ (k_idx - o) 0 :=
    carayol_P0_transition_eq hact hodd eT hΛ hθ₀ hpt0 hcoords0 hi_sub _
  have h_mul_tr : (P0.mul P0).transition (o, k_idx - o)
        (μ (.inl (.inl true)), μ (.inl (.inl false))) (CommRingCat.of ℂ) η =
      P0.transition o (μ (.inl (.inl true))) (CommRingCat.of ℂ) η *
        P0.transition (k_idx - o) (μ (.inl (.inl false))) (CommRingCat.of ℂ) η := rfl
  dsimp only
  rw [h_mul_tr, h_tr0, h_tr1, ← h_prod_rhs]
  exact carayol_pel_alg h0_ne h1_ne hc_card h_riem


end Lib.HilbertGalois.Carayol
