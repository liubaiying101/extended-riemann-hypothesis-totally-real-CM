module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertGalois.Carayol.CarayolAlgRankOne
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBActionAux
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import TauCeti.FieldTheory.Galois.Complex

/-!
# Rational `B`-Action & Free Rank-1 Lattice Generator

Proves `carayol_exists_B_action_and_gen`: lifts `(x.quatAct, c •)` on any complex Carayol fibre
to a `carayolAlg D E`-action `FB : carayolAlg D E →+* (V →L[ℂ] V)` and a free rank-1 generator
`v₀ : V` of the rational period lattice `ℚ · u.lattice`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Any complex fibre of a `CarayolThetaFamily X` carries a `carayolAlg D E`-action `FB` extending
`x.quatAct` on `𝒪` and `c •` on `𝓞 E`, and a free rank-1 rational lattice generator `v₀ : V`. -/
theorem carayol_exists_B_action_and_gen {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
    (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    (u : New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ)) :
    let V := Fin (carayolAbelianDim F) → ℂ
    ∃ (FB : carayolAlg D (cmCompositum F d) →+* (V →L[ℂ] V)) (v₀ : V),
      (∀ c : 𝓞 (cmCompositum F d), ∀ w : V,
        u.expMap (FB (algebraMap (cmCompositum F d) _ (c : cmCompositum F d)) w) = c • u.expMap w) ∧
      (∀ q : 𝒪.carrier, ∀ w : V,
        u.expMap (FB (quatMap (algebraMap F (cmCompositum F d)) q.val) w) = u.expMap w ≫ x.quatAct q) ∧
      (∀ b, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • FB b v₀ ∈ u.lattice) ∧
      Function.Injective (fun b : carayolAlg D (cmCompositum F d) ↦ FB b v₀) ∧
      (∀ l ∈ u.lattice, ∃ b, FB b v₀ = l) := by
  let E := cmCompositum F d
  let B := carayolAlg D E
  let V := Fin (carayolAbelianDim F) → ℂ
  have huniq (A₁ A₂ : V →L[ℂ] V) (h : ∀ w, u.expMap (A₁ w) = u.expMap (A₂ w)) : A₁ = A₂ := by
    have hlat (w : V) : (A₁ - A₂) w ∈ u.lattice := by
      rw [u.eq_zero_iff]; change u.expMap (A₁ w - A₂ w) = 0; rw [map_sub, h w, sub_self]
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp
      (isOpen_discrete ({⟨0, u.lattice.zero_mem⟩} : Set u.lattice)) ⟨0, u.lattice.zero_mem⟩ rfl
    ext1 w; apply sub_eq_zero.mp; change (A₁ - A₂) w = 0
    obtain ⟨n, hn⟩ := exists_nat_gt (‖(A₁ - A₂) w‖ / r)
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let c : ℂ := ((n + 1 : ℝ)⁻¹ : ℝ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hn_pos.ne')
    have hmem : c • (A₁ - A₂) w ∈ u.lattice := by rw [← map_smul]; exact hlat (c • w)
    have hnorm : ‖c • (A₁ - A₂) w‖ < r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
        inv_mul_lt_iff₀ hn_pos]
      have h1 : ‖(A₁ - A₂) w‖ < r * (n : ℝ) := by rwa [div_lt_iff₀ hr_pos, mul_comm] at hn
      nlinarith
    have h0 : (⟨c • (A₁ - A₂) w, hmem⟩ : u.lattice) = ⟨0, u.lattice.zero_mem⟩ :=
      Set.mem_singleton_iff.mp (hr (by
        change dist (c • (A₁ - A₂) w) 0 < r
        simpa [dist_zero_right] using hnorm))
    exact (smul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left hc_ne
  choose Fq hFq using fun q : 𝒪.carrier ↦ carayol_exists_quatLift x u q
  choose Gc hGc using fun c : 𝓞 E ↦ carayol_exists_smulLift x u c
  have hGc_one : Gc 1 = 1 := huniq _ _ fun w ↦ by rw [hGc 1, one_smul]; rfl
  have hGc_add (a b : 𝓞 E) : Gc (a + b) = Gc a + Gc b := huniq _ _ fun w ↦ by
    rw [hGc, add_smul, add_apply, map_add, hGc, hGc]
  have hGc_mul (a b : 𝓞 E) : Gc (a * b) = Gc a * Gc b := huniq _ _ fun w ↦ by
    rw [hGc, mul_smul, mul_apply_eq_comp, hGc, hGc]
  have hFq_one : Fq 1 = 1 := huniq _ _ fun w ↦ by
    rw [hFq 1]; change u.expMap w ≫ x.quatAct 1 = u.expMap w
    apply x.isGroupBaseChange.pointEquiv.injective
    rw [CarayolThetaObject.pointEquiv_quatAct, X.quatAct_one, Category.comp_id]
  have hFq_add (q₁ q₂ : 𝒪.carrier) : Fq (q₁ + q₂) = Fq q₁ + Fq q₂ := huniq _ _ fun w ↦ by
    rw [hFq, add_apply, map_add, hFq, hFq]
    apply x.isGroupBaseChange.pointEquiv.injective
    rw [map_add, CarayolThetaObject.pointEquiv_quatAct, CarayolThetaObject.pointEquiv_quatAct,
      CarayolThetaObject.pointEquiv_quatAct, X.quatAct_add, AddMonObj.comp_add]
  have hFq_mul (q₁ q₂ : 𝒪.carrier) : Fq (q₁ * q₂) = Fq q₁ * Fq q₂ := huniq _ _ fun w ↦ by
    rw [hFq, mul_apply_eq_comp, hFq, hFq]
    apply x.isGroupBaseChange.pointEquiv.injective
    rw [CarayolThetaObject.pointEquiv_quatAct, CarayolThetaObject.pointEquiv_quatAct,
      CarayolThetaObject.pointEquiv_quatAct, X.quatAct_mul, ← Category.assoc]
  have hcomm (c : 𝓞 E) (q : 𝒪.carrier) : Gc c * Fq q = Fq q * Gc c := huniq _ _ fun w ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hGc, hFq, hFq, hGc]
    have h1 := congrArg (u.expMap w ≫ ·) ((x.quatAct_isLinear q).smul_id_comp c)
    simpa only [← Category.assoc, New.ModuleObj.comp_smul, Category.comp_id] using h1.symm
  have hFq_int (a : 𝓞 F) : Fq ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      Gc (algebraMap (𝓞 F) (𝓞 E) a) := huniq _ _ fun w ↦ by
    rw [hFq, hGc]; apply x.isGroupBaseChange.pointEquiv.injective
    rw [CarayolThetaObject.pointEquiv_quatAct, X.quatAct_int, map_smul,
      New.ModuleObj.comp_smul, Category.comp_id]
  have hnat_Gc (n : ℕ) : Gc (n : 𝓞 E) = (n : ℂ) • (1 : V →L[ℂ] V) := huniq _ _ fun w ↦ by
    rw [hGc]; induction n with
    | zero => simp [zero_smul]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ih, Nat.cast_succ, add_smul, one_smul,
        add_apply, map_add]; rfl
  have hclear_E (a : E) : ∃ m : ℕ, 0 < m ∧ ∃ a₀ : 𝓞 E, (a₀ : E) = (m : E) * a :=
    carayol_exists_pos_nat_mul_isIntegral a
  let GE_fun (a : E) : V →L[ℂ] V :=
    ((hclear_E a).choose : ℂ)⁻¹ • Gc (hclear_E a).choose_spec.2.choose
  have hGE_eq (a : E) {m : ℕ} (hm : 0 < m) {a₀ : 𝓞 E} (ha₀ : (a₀ : E) = (m : E) * a) :
      GE_fun a = (m : ℂ)⁻¹ • Gc a₀ := by
    let m₁ := (hclear_E a).choose; let a₁ := (hclear_E a).choose_spec.2.choose
    have hm₁ : 0 < m₁ := (hclear_E a).choose_spec.1
    have ha₁ : (a₁ : E) = (m₁ : E) * a := (hclear_E a).choose_spec.2.choose_spec
    have hmul : (m : 𝓞 E) * a₁ = (m₁ : 𝓞 E) * a₀ := Subtype.ext <| by
      change ((m : 𝓞 E) : E) * (a₁ : E) = ((m₁ : 𝓞 E) : E) * (a₀ : E)
      rw [show ((m : 𝓞 E) : E) = (m : E) from rfl, show ((m₁ : 𝓞 E) : E) = (m₁ : E) from rfl,
        ha₁, ha₀]; ring
    have hG := congrArg Gc hmul
    rw [hGc_mul, hGc_mul, hnat_Gc, hnat_Gc, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul] at hG
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hm₁C : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
    have h2 := congrArg (fun T : V →L[ℂ] V ↦ (m : ℂ)⁻¹ • ((m₁ : ℂ)⁻¹ • T)) hG
    rw [smul_smul, smul_smul, smul_smul, smul_smul,
      show (m : ℂ)⁻¹ * (m₁ : ℂ)⁻¹ * (m : ℂ) = (m₁ : ℂ)⁻¹ by field_simp [hmC, hm₁C],
      show (m : ℂ)⁻¹ * (m₁ : ℂ)⁻¹ * (m₁ : ℂ) = (m : ℂ)⁻¹ by field_simp [hmC, hm₁C]] at h2
    exact h2
  let GE : E →+* (V →L[ℂ] V) :=
    { toFun := GE_fun
      map_one' := by rw [hGE_eq 1 one_pos (a₀ := 1) (by simp), hGc_one]; simp
      map_zero' := by rw [hGE_eq 0 one_pos (a₀ := 0) (by simp),
        show Gc 0 = 0 from by have := hGc_add 0 0; simpa using this.symm, smul_zero]
      map_add' := fun a b ↦ by
        obtain ⟨m₁, hm₁, a₁, ha₁⟩ := hclear_E a; obtain ⟨m₂, hm₂, b₂, hb₂⟩ := hclear_E b
        have h12 : (((m₂ : 𝓞 E) * a₁ + (m₁ : 𝓞 E) * b₂ : 𝓞 E) : E) = ((m₁ * m₂ : ℕ) : E) * (a + b) := by
          change ((m₂ : 𝓞 E) : E) * (a₁ : E) + ((m₁ : 𝓞 E) : E) * (b₂ : E) = _
          rw [show ((m₂ : 𝓞 E) : E) = (m₂ : E) from rfl, show ((m₁ : 𝓞 E) : E) = (m₁ : E) from rfl,
            ha₁, hb₂]; push_cast; ring
        rw [hGE_eq (a + b) (Nat.mul_pos hm₁ hm₂) h12, hGE_eq a hm₁ ha₁, hGE_eq b hm₂ hb₂,
          hGc_add, hGc_mul, hGc_mul, hnat_Gc, hnat_Gc, smul_mul_assoc, smul_mul_assoc,
          one_mul, one_mul, smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;>
          (push_cast; field_simp [Nat.cast_ne_zero.mpr hm₁.ne', Nat.cast_ne_zero.mpr hm₂.ne'])
      map_mul' := fun a b ↦ by
        obtain ⟨m₁, hm₁, a₁, ha₁⟩ := hclear_E a; obtain ⟨m₂, hm₂, b₂, hb₂⟩ := hclear_E b
        have h12 : ((a₁ * b₂ : 𝓞 E) : E) = ((m₁ * m₂ : ℕ) : E) * (a * b) := by
          change (a₁ : E) * (b₂ : E) = _
          rw [ha₁, hb₂]; push_cast; ring
        rw [hGE_eq (a * b) (Nat.mul_pos hm₁ hm₂) h12, hGE_eq a hm₁ ha₁, hGE_eq b hm₂ hb₂,
          hGc_mul, smul_mul_smul_comm]; congr 1; push_cast; ring }
  have hclear_D (q : D.Carrier) : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • q ∈ 𝒪.carrier :=
    carayol_exists_pos_zsmul_mem_quatOrder 𝒪 q
  let FD_fun (q : D.Carrier) : V →L[ℂ] V :=
    ((hclear_D q).choose : ℂ)⁻¹ • Fq ⟨((hclear_D q).choose : ℤ) • q, (hclear_D q).choose_spec.2⟩
  have hFD_eq (q : D.Carrier) {m : ℕ} (hm : 0 < m) (hq : (m : ℤ) • q ∈ 𝒪.carrier) :
      FD_fun q = (m : ℂ)⁻¹ • Fq ⟨(m : ℤ) • q, hq⟩ := by
    let m₁ := (hclear_D q).choose; have hm₁ : 0 < m₁ := (hclear_D q).choose_spec.1
    have hq₁ := (hclear_D q).choose_spec.2
    have hmul : (⟨algebraMap F D.Carrier (m : 𝓞 F), 𝒪.int_mem (m : 𝓞 F)⟩ : 𝒪.carrier) *
        ⟨(m₁ : ℤ) • q, hq₁⟩ =
        ⟨algebraMap F D.Carrier (m₁ : 𝓞 F), 𝒪.int_mem (m₁ : 𝓞 F)⟩ * ⟨(m : ℤ) • q, hq⟩ := by
      apply Subtype.ext
      change algebraMap F D.Carrier ((m : 𝓞 F) : F) * ((m₁ : ℤ) • q) =
        algebraMap F D.Carrier ((m₁ : 𝓞 F) : F) * ((m : ℤ) • q)
      rw [show ((m : 𝓞 F) : F) = (m : F) from rfl, show ((m₁ : 𝓞 F) : F) = (m₁ : F) from rfl,
        map_natCast, map_natCast, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, Int.cast_natCast,
        ← mul_assoc, ← mul_assoc, Nat.cast_comm]
    have hF := congrArg Fq hmul
    rw [hFq_mul, hFq_mul, hFq_int, hFq_int, map_natCast, map_natCast, hnat_Gc, hnat_Gc,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul] at hF
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hm₁C : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
    have h2 := congrArg (fun T : V →L[ℂ] V ↦ (m : ℂ)⁻¹ • ((m₁ : ℂ)⁻¹ • T)) hF
    rw [smul_smul, smul_smul, smul_smul, smul_smul,
      show (m : ℂ)⁻¹ * (m₁ : ℂ)⁻¹ * (m : ℂ) = (m₁ : ℂ)⁻¹ by field_simp [hmC, hm₁C],
      show (m : ℂ)⁻¹ * (m₁ : ℂ)⁻¹ * (m₁ : ℂ) = (m : ℂ)⁻¹ by field_simp [hmC, hm₁C]] at h2
    exact h2
  have hFD_comm (a : E) (q : D.Carrier) : GE a * FD_fun q = FD_fun q * GE a := by
    obtain ⟨m₁, hm₁, a₁, ha₁⟩ := hclear_E a; obtain ⟨m₂, hm₂, hq₂⟩ := hclear_D q
    rw [show GE a = GE_fun a from rfl, hGE_eq a hm₁ ha₁, hFD_eq q hm₂ hq₂,
      smul_mul_smul_comm, smul_mul_smul_comm, hcomm, mul_comm (m₁ : ℂ)⁻¹]
  have hFD_mul (q₁ q₂ : D.Carrier) : FD_fun (q₁ * q₂) = FD_fun q₁ * FD_fun q₂ := by
    obtain ⟨m₁, hm₁, hq₁⟩ := hclear_D q₁; obtain ⟨m₂, hm₂, hq₂⟩ := hclear_D q₂
    have h12 : ((m₁ * m₂ : ℕ) : ℤ) • (q₁ * q₂) ∈ 𝒪.carrier := by
      have : ((m₁ * m₂ : ℕ) : ℤ) • (q₁ * q₂) = ((m₁ : ℤ) • q₁) * ((m₂ : ℤ) • q₂) := by
        rw [smul_mul_smul_comm, Nat.cast_mul]
      rw [this]; exact 𝒪.carrier.mul_mem hq₁ hq₂
    rw [hFD_eq (q₁ * q₂) (Nat.mul_pos hm₁ hm₂) h12, hFD_eq q₁ hm₁ hq₁, hFD_eq q₂ hm₂ hq₂,
      smul_mul_smul_comm, ← hFq_mul]
    congr 1; · push_cast; ring
    · congr 1; apply Subtype.ext
      change ((m₁ * m₂ : ℕ) : ℤ) • (q₁ * q₂) = ((m₁ : ℤ) • q₁) * ((m₂ : ℤ) • q₂)
      rw [smul_mul_smul_comm, Nat.cast_mul]
  have hFD_alg (c : F) : FD_fun (algebraMap F D.Carrier c) = GE (algebraMap F E c) := by
    obtain ⟨m_n, hmn, c₁, hc₁⟩ := carayol_exists_pos_nat_mul_isIntegral c
    have hD_mem : (m_n : ℤ) • algebraMap F D.Carrier c ∈ 𝒪.carrier := by
      have heq : (m_n : ℤ) • algebraMap F D.Carrier c = algebraMap F D.Carrier (c₁ : F) := by
        rw [hc₁, map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast]
      rw [heq]; exact 𝒪.int_mem c₁
    have hE_eq : ((algebraMap (𝓞 F) (𝓞 E) c₁ : 𝓞 E) : E) = (m_n : E) * algebraMap F E c := by
      change algebraMap F E (c₁ : F) = _; rw [hc₁, map_mul, map_natCast]
    rw [hFD_eq _ hmn hD_mem, show GE (algebraMap F E c) = GE_fun _ from rfl, hGE_eq _ hmn hE_eq,
      ← hFq_int c₁]
    congr 2; apply Subtype.ext
    change (m_n : ℤ) • algebraMap F D.Carrier c = algebraMap F D.Carrier (c₁ : F)
    rw [hc₁, map_mul, map_natCast, zsmul_eq_mul]; simp
  let mI := FD_fun ⟨0, 1, 0, 0⟩; let mJ := FD_fun ⟨0, 0, 1, 0⟩; let mK := FD_fun ⟨0, 0, 0, 1⟩
  have hmI_sq : mI * mI = GE (algebraMap F E D.a) := by
    rw [← hFD_mul, ← hFD_alg]; congr 1; ext <;> simp [Algebra.algebraMap_eq_smul_one]
  have hmJ_sq : mJ * mJ = GE (algebraMap F E D.b) := by
    rw [← hFD_mul, ← hFD_alg]; congr 1; ext <;> simp [Algebra.algebraMap_eq_smul_one]
  have hmIJ : mI * mJ = mK := by rw [← hFD_mul]; congr 1; ext <;> simp
  have hmJI : mJ * mI = -mK := by
    have hneg : FD_fun (-⟨0, 0, 0, 1⟩) = -mK := by
      have := hFD_mul (algebraMap F D.Carrier (-1)) ⟨0, 0, 0, 1⟩
      rw [hFD_alg, map_neg, map_one, map_neg, map_one, neg_mul, one_mul] at this
      simpa [mK] using this
    rw [← hFD_mul, ← hneg]; congr 1; ext <;> simp
  let FB : B →+* (V →L[ℂ] V) :=
    carayolQuatRingHom (algebraMap F E D.a) (algebraMap F E D.b) GE mI mJ mK
      (fun a ↦ hFD_comm a _) (fun a ↦ hFD_comm a _) (fun a ↦ hFD_comm a _) hmI_sq hmJ_sq hmIJ hmJI
  have hFB_E (c : 𝓞 E) (w : V) :
      u.expMap (FB (algebraMap E B (c : E)) w) = c • u.expMap w := by
    have h1 : FB (algebraMap E B (c : E)) = Gc c := by
      change GE (c : E) + GE 0 * mI + GE 0 * mJ + GE 0 * mK = Gc c
      rw [map_zero, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
      change GE_fun (c : E) = Gc c
      rw [hGE_eq (c : E) one_pos (a₀ := c) (by simp), Nat.cast_one, inv_one, one_smul]
    rw [h1, hGc]
  have hFB_D (q : 𝒪.carrier) (w : V) :
      u.expMap (FB (quatMap (algebraMap F E) q.val) w) = u.expMap w ≫ x.quatAct q := by
    have h1 : FB (quatMap (algebraMap F E) q.val) = Fq q := by
      have hdec : q.val = algebraMap F D.Carrier q.val.re +
          algebraMap F D.Carrier q.val.imI * ⟨0, 1, 0, 0⟩ +
          algebraMap F D.Carrier q.val.imJ * ⟨0, 0, 1, 0⟩ +
          algebraMap F D.Carrier q.val.imK * ⟨0, 0, 0, 1⟩ := by
        ext <;> simp [Algebra.algebraMap_eq_smul_one]
      have hFD_add (q₁ q₂ : D.Carrier) : FD_fun (q₁ + q₂) = FD_fun q₁ + FD_fun q₂ := by
        obtain ⟨m₁, hm₁, h₁⟩ := hclear_D q₁; obtain ⟨m₂, hm₂, h₂⟩ := hclear_D q₂
        have h12 : ((m₁ * m₂ : ℕ) : ℤ) • (q₁ + q₂) ∈ 𝒪.carrier := by
          rw [Nat.cast_mul, smul_add]
          exact 𝒪.carrier.add_mem (by rw [mul_comm (m₁ : ℤ), mul_smul]; exact 𝒪.carrier.toAddSubgroup.zsmul_mem h₁ m₂)
            (by rw [mul_smul]; exact 𝒪.carrier.toAddSubgroup.zsmul_mem h₂ m₁)
        rw [hFD_eq (q₁ + q₂) (Nat.mul_pos hm₁ hm₂) h12, hFD_eq q₁ hm₁ h₁, hFD_eq q₂ hm₂ h₂]
        have hsub : (⟨((m₁ * m₂ : ℕ) : ℤ) • (q₁ + q₂), h12⟩ : 𝒪.carrier) =
            ⟨algebraMap F D.Carrier (m₂ : 𝓞 F), 𝒪.int_mem (m₂ : 𝓞 F)⟩ * ⟨(m₁ : ℤ) • q₁, h₁⟩ +
            ⟨algebraMap F D.Carrier (m₁ : 𝓞 F), 𝒪.int_mem (m₁ : 𝓞 F)⟩ * ⟨(m₂ : ℤ) • q₂, h₂⟩ := by
          apply Subtype.ext
          change ((m₁ * m₂ : ℕ) : ℤ) • (q₁ + q₂) =
            algebraMap F D.Carrier ((m₂ : 𝓞 F) : F) * ((m₁ : ℤ) • q₁) +
            algebraMap F D.Carrier ((m₁ : 𝓞 F) : F) * ((m₂ : ℤ) • q₂)
          rw [show ((m₂ : 𝓞 F) : F) = (m₂ : F) from rfl, show ((m₁ : 𝓞 F) : F) = (m₁ : F) from rfl,
            map_natCast, map_natCast, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
            Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_add,
            ← mul_assoc, ← mul_assoc, Nat.cast_comm m₂ (m₁ : D.Carrier)]
        rw [hsub, hFq_add, hFq_mul, hFq_mul, hFq_int, hFq_int, map_natCast, map_natCast,
          hnat_Gc, hnat_Gc, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, smul_add,
          smul_smul, smul_smul]
        congr 1 <;> congr 1 <;>
          (push_cast; field_simp [Nat.cast_ne_zero.mpr hm₁.ne', Nat.cast_ne_zero.mpr hm₂.ne'])
      have hFD_q : FD_fun q.val = Fq q := by simp [hFD_eq q.val one_pos (by simp)]
      rw [← hFD_q]; conv_rhs => rw [hdec]
      rw [hFD_add, hFD_add, hFD_add, hFD_mul, hFD_mul, hFD_mul, hFD_alg, hFD_alg, hFD_alg, hFD_alg]; rfl
    rw [h1, hFq]
  let W : Submodule ℚ V := Submodule.span ℚ (u.lattice : Set V)
  have hW_mem (b : B) {v : V} (hv : v ∈ W) : FB b v ∈ W := by
    have hb_ord : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • b ∈ carayolOrder 𝒪 d :=
      carayol_exists_pos_zsmul_mem_of_mem_span_rat (carayolOrder 𝒪 d).toAddSubgroup
        ((carayolOrder_span_rat 𝒪 d).symm ▸ Submodule.mem_top)
    have hord_lat : ∀ r ∈ carayolOrder 𝒪 d, ∀ l ∈ u.lattice, FB r l ∈ u.lattice := by
      intro r hr
      refine Subring.closure_induction (p := fun r _ ↦ ∀ l ∈ u.lattice, FB r l ∈ u.lattice)
        (fun y hy l hl ↦ ?_) (fun l _ ↦ by simp) (fun l hl ↦ by simpa using hl)
        (fun x y _ _ hx hy l hl ↦ by rw [map_add, add_apply]; exact u.lattice.add_mem (hx l hl) (hy l hl))
        (fun x _ hx l hl ↦ by rw [map_neg, neg_apply]; exact u.lattice.neg_mem (hx l hl))
        (fun x y _ _ hx hy l hl ↦ by rw [map_mul, mul_apply_eq_comp]; exact hx _ (hy l hl)) hr
      rcases hy with ⟨c, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [u.eq_zero_iff]
        change u.expMap (FB (algebraMap E B (c : E)) l) = 0
        rw [hFB_E, (u.eq_zero_iff _).mp hl, smul_zero]
      · rw [u.eq_zero_iff, hFB_D ⟨q, hq⟩, (u.eq_zero_iff _).mp hl]
        exact (IsAddMonHom.addMonoidHom (x.quatAct ⟨q, hq⟩) _).map_zero
    obtain ⟨m, hm, hmb⟩ := hb_ord
    refine Submodule.span_induction (fun l hl ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun q x _ hx ↦ by
        rw [show FB b (q • x) = q • FB b x from by
          rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ, map_smul]]
        exact W.smul_mem q hx) hv
    have hmul : (m : ℚ) • FB b l = FB ((m : ℤ) • b) l := by
      rw [map_zsmul, smul_apply, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ]
    rw [show FB b l = (m : ℚ)⁻¹ • ((m : ℚ) • FB b l) by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul], hmul]
    exact W.smul_mem _ (Submodule.subset_span (hord_lat _ hmb l hl))
  let _ : Module B W :=
    { smul := fun b w ↦ ⟨FB b w.1, hW_mem b w.2⟩
      one_smul := fun w ↦ Subtype.ext (by change FB 1 w.1 = w.1; simp)
      mul_smul := fun a b w ↦ Subtype.ext (by change FB (a * b) w.1 = FB a (FB b w.1); rw [map_mul]; rfl)
      smul_zero := fun b ↦ Subtype.ext (by change FB b 0 = 0; simp)
      smul_add := fun b w₁ w₂ ↦ Subtype.ext (by change FB b (w₁.1 + w₂.1) = FB b w₁.1 + FB b w₂.1; simp)
      add_smul := fun a b w ↦ Subtype.ext (by change FB (a + b) w.1 = FB a w.1 + FB b w.1; simp)
      zero_smul := fun w ↦ Subtype.ext (by change FB 0 w.1 = 0; simp) }
  let _ : Module E W := Module.compHom W (algebraMap E B)
  have _ : IsScalarTower E B W :=
    ⟨fun c b w ↦ Subtype.ext (by
      change FB (c • b) w.1 = FB (algebraMap E B c) (FB b w.1)
      rw [Algebra.smul_def, map_mul]; rfl)⟩
  have _ : IsScalarTower ℚ E W :=
    ⟨fun q c w ↦ Subtype.ext (by
      change FB (algebraMap E B (q • c)) w.1 = q • FB (algebraMap E B c) w.1
      rw [Algebra.smul_def, map_mul, map_mul, mul_apply_eq_comp]
      have hq : FB (algebraMap E B (algebraMap ℚ E q)) = (q : ℂ) • (1 : V →L[ℂ] V) := by
        have h1 : FB (algebraMap E B (algebraMap ℚ E q)) = GE (q : E) := by
          change GE (q : E) + GE 0 * mI + GE 0 * mJ + GE 0 * mK = GE (q : E); simp
        rw [h1]
        have hden : ((q.den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hGE_n (n : ℕ) : GE (n : E) = (n : ℂ) • (1 : V →L[ℂ] V) := by
          change GE_fun (n : E) = _; rw [hGE_eq (n : E) one_pos (a₀ := (n : 𝓞 E)) (by simp), hnat_Gc]; simp
        have hGE_z (z : ℤ) : GE (z : E) = (z : ℂ) • (1 : V →L[ℂ] V) := by
          rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
          · simpa using hGE_n n
          · rw [Int.cast_neg, map_neg, Int.cast_natCast, hGE_n n]; simp
        have hmul : ((q.den : ℕ) : ℂ) • GE (q : E) = (q.num : ℂ) • (1 : V →L[ℂ] V) := by
          rw [← hGE_z q.num, ← one_mul (GE (q : E)), ← smul_mul_assoc, ← hGE_n q.den, ← map_mul]
          congr 1; rw [← Rat.cast_natCast, ← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num, Rat.cast_intCast]
        have h2 := congrArg (((q.den : ℕ) : ℂ)⁻¹ • ·) hmul
        rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_smul] at h2
        rw [h2]; congr 1; rw [Rat.cast_def, div_eq_inv_mul]
      rw [hq, smul_apply, one_apply_eq_self, Rat.cast_smul_eq_qsmul ℂ])⟩
  have hfin_W : Module.finrank ℚ W = 2 * carayolAbelianDim F := by
    let bZ := Module.Free.chooseBasis ℤ u.lattice
    let bR : Module.Basis _ ℝ V := bZ.ofZLatticeBasis ℝ u.lattice
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ u.lattice) = 2 * carayolAbelianDim F := by
      have h1 := Module.finrank_eq_card_basis bR
      have h2 := Module.finrank_mul_finrank ℝ ℂ V
      rw [Complex.finrank_real_complex, Module.finrank_fin_fun] at h2; omega
    have hli : LinearIndependent ℚ (fun i ↦ (⟨(bZ i : V), Submodule.subset_span (bZ i).2⟩ : W)) := by
      refine LinearIndependent.of_comp W.subtype ?_
      have hR : LinearIndependent ℚ bR := bR.linearIndependent.restrict_scalars' ℚ
      convert hR using 1; funext i; exact (bZ.ofZLatticeBasis_apply ℝ u.lattice i).symm
    have hsp : ⊤ ≤ Submodule.span ℚ (Set.range fun i ↦ (⟨(bZ i : V), Submodule.subset_span (bZ i).2⟩ : W)) := by
      intro w _
      refine Submodule.span_induction
        (p := fun x (hx : x ∈ W) ↦ (⟨x, hx⟩ : W) ∈
          Submodule.span ℚ (Set.range fun i ↦ (⟨(bZ i : V), Submodule.subset_span (bZ i).2⟩ : W)))
        (fun l hl ↦ ?_) (Submodule.zero_mem _)
        (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
        (fun q _ _ hx ↦ Submodule.smul_mem _ q hx) w.2
      have hrep := bZ.sum_repr ⟨l, hl⟩
      have hval : (⟨l, Submodule.subset_span hl⟩ : W) =
          ∑ i, (bZ.repr ⟨l, hl⟩ i : ℚ) • (⟨(bZ i : V), Submodule.subset_span (bZ i).2⟩ : W) := by
        apply Subtype.ext
        have h1 : (∑ i, (bZ.repr ⟨l, hl⟩ i) • (bZ i : V)) = l := by
          simpa only [map_sum, Submodule.coe_subtype, SetLike.val_smul] using
            congrArg u.lattice.subtype hrep
        change l = W.subtype (∑ i, (bZ.repr ⟨l, hl⟩ i : ℚ) • (⟨(bZ i : V), Submodule.subset_span (bZ i).2⟩ : W))
        rw [map_sum]
        refine h1.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        change (bZ.repr ⟨l, hl⟩ i) • (bZ i : V) = (bZ.repr ⟨l, hl⟩ i : ℚ) • (bZ i : V)
        exact (Int.cast_smul_eq_zsmul ℚ (bZ.repr ⟨l, hl⟩ i) (bZ i : V)).symm
      rw [hval]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), hcard]
  have _ : Module.Finite ℚ W := Module.finite_of_finrank_pos (by
    rw [hfin_W]; unfold carayolAbelianDim; have : 0 < Module.finrank ℚ F := Module.finrank_pos; omega)
  have _ : Module.Finite E W := Module.Finite.of_restrictScalars_finite ℚ E W
  have hfin_EW : Module.finrank E W = 4 := by
    have hmul := Module.finrank_mul_finrank ℚ E W
    have hd0 : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
    have hE_deg : Module.finrank ℚ E = 2 * Module.finrank ℚ F := by
      rw [← Module.finrank_mul_finrank ℚ F E, cmCompositum_finrank_eq_two F hd0, mul_comm]
    rw [hfin_W, hE_deg] at hmul; unfold carayolAbelianDim at hmul
    exact mul_left_cancel₀ (Nat.mul_pos two_pos Module.finrank_pos).ne' (hmul.trans (by ring))
  obtain ⟨w₀, hw₀_bij⟩ := carayolAlg_module_free_rank_one (D := D) W hfin_EW
  refine ⟨FB, w₀.1, hFB_E, hFB_D, fun b ↦ ?_, fun b₁ b₂ h ↦ hw₀_bij.1 (Subtype.ext h), fun l hl ↦ ?_⟩
  · exact carayol_exists_pos_zsmul_mem_of_mem_span_rat u.lattice.toAddSubgroup (b • w₀).2
  · obtain ⟨b, hb⟩ := hw₀_bij.2 ⟨l, Submodule.subset_span hl⟩
    exact ⟨b, congrArg Subtype.val hb⟩

end Lib.HilbertGalois.Carayol
