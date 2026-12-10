module

public import Lib.HilbertGalois.Carayol.CarayolFiberLocalTerm
public import Lib.HilbertGalois.Carayol.HeckeCorrespondence
public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.LocalGL.Iwahori.ParahoricStructure
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
import TauCeti.LinearAlgebra.Trace.Nilpotent

/-! # Pro-`p` Iwahori `U_t` invertibility, no central intersection, and `K7` nilpotency contradiction -/
@[expose] public section
noncomputable section
open NumberField Matrix Submodule Valued
open scoped Quaternion NumberField Matrix Classical
namespace Lib.HilbertGalois.Carayol

section IwahoriSubgroups
variable {F : Type} [Field F] [NumberField F]

/-- Local `GL₂(F_v)` projection `Dˣ(𝔸_F^f) →* GL₂(F_v)` via `φ_v : D_v ≃ₐ M₂(F_v)`. -/
def carayolLocalMatrixAt (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    D.QuatAdelic →* GL (Fin 2) (New.LocField v) := (Units.map φ_v.toMonoidHom).comp (D.evalAt v)
private lemma continuous_quat_coord {T : Type*} [TopologicalSpace T] {c₁ c₂ c₃ : T} (i : Fin 4) :
    Continuous (fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ QuaternionAlgebra.equivTuple c₁ c₂ c₃ x i) := (continuous_apply i).comp continuous_induced_dom
theorem continuous_carayolLocalMatrixAt (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) : Continuous (carayolLocalMatrixAt D v φ_v) := by
  have hev : Continuous (quatMap (New.evalAt v) : D.AdelicRing → D.atFinPlace v) := continuous_induced_rng.mpr <| continuous_pi fun i ↦ by
    fin_cases i <;> [exact (New.continuous_evalAt v).comp (continuous_quat_coord 0); exact (New.continuous_evalAt v).comp (continuous_quat_coord 1); exact (New.continuous_evalAt v).comp (continuous_quat_coord 2); exact (New.continuous_evalAt v).comp (continuous_quat_coord 3)]
  have hφ : Continuous φ_v := by
    let e₁ : D.atFinPlace v := ⟨1,0,0,0⟩; let e₂ : D.atFinPlace v := ⟨0,1,0,0⟩; let e₃ : D.atFinPlace v := ⟨0,0,1,0⟩; let e₄ : D.atFinPlace v := ⟨0,0,0,1⟩
    have hdec (x : D.atFinPlace v) : φ_v x = x.re • φ_v e₁ + x.imI • φ_v e₂ + x.imJ • φ_v e₃ + x.imK • φ_v e₄ := by
      have hx : x = x.re • e₁ + x.imI • e₂ + x.imJ • e₃ + x.imK • e₄ := QuaternionAlgebra.ext (by simp [e₁,e₂,e₃,e₄]) (by simp [e₁,e₂,e₃,e₄]) (by simp [e₁,e₂,e₃,e₄]) (by simp [e₁,e₂,e₃,e₄])
      conv_lhs => rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rw [show (fun x : D.atFinPlace v ↦ (φ_v x) i j) = fun x ↦ x.re * (φ_v e₁) i j + x.imI * (φ_v e₂) i j + x.imJ * (φ_v e₃) i j + x.imK * (φ_v e₄) i j from funext fun x ↦ by rw [hdec x]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]]
    exact ((((continuous_quat_coord 0).mul continuous_const).add ((continuous_quat_coord 1).mul continuous_const)).add ((continuous_quat_coord 2).mul continuous_const)).add ((continuous_quat_coord 3).mul continuous_const)
  exact Units.continuous_iff.mpr ⟨(hφ.comp hev).comp Units.continuous_val, (hφ.comp hev).comp Units.continuous_coe_inv⟩

/-- Iwahori `K_0(v) ≤ K` and pro-`p` Iwahori `K_1(v) ≤ K_0(v)`. -/
def carayolIwahoriAt (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (K : Subgroup D.QuatAdelic) : Subgroup D.QuatAdelic :=
  K ⊓ (New.blockParahoric (F := New.LocField v) (N := 2) id).comap (carayolLocalMatrixAt D v φ_v)
def carayolProIwahoriAt (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (K : Subgroup D.QuatAdelic) : Subgroup D.QuatAdelic :=
  K ⊓ (New.proIwahori (n := Fin 2) (F := New.LocField v)).comap (carayolLocalMatrixAt D v φ_v)
private lemma proIwahori_mem_localIntGL {v : New.FinPlace F} {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ New.proIwahori) : M ∈ New.localIntGL (Fin 2) v :=
  New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp hM).1 i j), fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp (New.proIwahori.inv_mem hM)).1 i j)⟩
theorem carayolProIwahoriAt_le_iwahori (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (K : Subgroup D.QuatAdelic) : carayolProIwahoriAt D v φ_v K ≤ carayolIwahoriAt D v φ_v K :=
  fun _ ⟨hgK, hg⟩ ↦ ⟨hgK, proIwahori_mem_localIntGL hg, (New.mem_proIwahori.mp hg).2.1⟩
theorem carayolProIwahoriAt_le (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (K : Subgroup D.QuatAdelic) : carayolProIwahoriAt D v φ_v K ≤ K := inf_le_left
theorem isOpen_carayolIwahoriAt (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) {K : Subgroup D.QuatAdelic} (hK : IsOpen (K : Set D.QuatAdelic)) : IsOpen (carayolIwahoriAt D v φ_v K : Set D.QuatAdelic) :=
  hK.inter <| (New.residuePreimage (F := New.LocField v) _ _ _).isOpen.preimage (continuous_carayolLocalMatrixAt D v φ_v)
theorem isOpen_carayolProIwahoriAt (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) {K : Subgroup D.QuatAdelic} (hK : IsOpen (K : Set D.QuatAdelic)) : IsOpen (carayolProIwahoriAt D v φ_v K : Set D.QuatAdelic) :=
  hK.inter <| New.isOpen_proIwahori.preimage (continuous_carayolLocalMatrixAt D v φ_v)
private lemma evalAt_singleQuatUnit_self' (D : QuatAlg F) (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)
private lemma evalAt_singleQuatUnit_ne' (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])
theorem isMaximalCompactAt_proIwahori_of_ne (D : QuatAlg F) {v₁ v : New.FinPlace F} (hne : v ≠ v₁) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v φ_v) : IsMaximalCompactAt D (carayolProIwahoriAt D v₁ φ₁ K) v φ_v :=
  ⟨fun g ↦ ⟨hmax.1 g, by change carayolLocalMatrixAt D v₁ φ₁ _ ∈ New.proIwahori; simp [carayolLocalMatrixAt, evalAt_singleQuatUnit_ne' D hne.symm]⟩, fun k hk ↦ hmax.2 k hk.1⟩
end IwahoriSubgroups

section NoCentralIntersection
variable {F : Type} [Field F] [NumberField F]

/-- General Hecke operator for `K' g₀ K'` and strictly dominant pro-`p` Iwahori operator `U_t` (`diag(ϖ, ϖ⁻¹)`). -/
def indefQuatHeckeOp {D : QuatAlg F} {V : Type*} [AddCommGroup V] [Module ℂ V] (g₀ : D.QuatAdelic) (K' : Subgroup D.QuatAdelic) : (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) where
  toFun f z := quatHeckeOp g₀ K' (f z); map_add' _ _ := funext fun _ ↦ map_add (quatHeckeOp g₀ K') _ _; map_smul' c f := funext fun z ↦ map_smul (quatHeckeOp g₀ K') c (f z)
def indefQuatHeckeUt (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) (K' : Subgroup D.QuatAdelic) {V : Type*} [AddCommGroup V] [Module ℂ V] : (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) :=
  indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁)⁻¹) K'
private lemma localMatrixAt_diagAtPlace (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (a b : (New.LocField v)ˣ) : carayolLocalMatrixAt D v φ_v (D.diagAtPlace v φ_v a b) = TauCeti.diagGL ![a, b] :=
  Units.ext <| by simp [carayolLocalMatrixAt, QuatAlg.diagAtPlace, evalAt_singleQuatUnit_self']
private lemma localMatrixAt_single (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) (M : GL (Fin 2) (New.LocField v₁)) : carayolLocalMatrixAt D v₁ φ₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M)) = M :=
  Units.ext <| by simp [carayolLocalMatrixAt, evalAt_singleQuatUnit_self']
private lemma units_map_symm_self (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) (u : (D.atFinPlace v₁)ˣ) : Units.map φ₁.symm.toMonoidHom (Units.map φ₁.toMonoidHom u) = u := Units.ext (φ₁.symm_apply_apply u.1)
private lemma diagGL_two_val {R : Type*} [CommRing R] (a b : Rˣ) : (TauCeti.diagGL ![a, b] : Matrix (Fin 2) (Fin 2) R) = !![a.1, 0; 0, b.1] := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma diagGL_two_inv {R : Type*} [CommRing R] (a b : Rˣ) : (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] :=
  (eq_inv_of_mul_eq_one_right (Units.ext <| by rw [Units.val_mul, diagGL_two_val, diagGL_two_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])).symm
private lemma v_uniformizer_lt_one (v : New.FinPlace F) : Valued.v (New.uniformizer v).val < 1 := by rw [New.v_uniformizer, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
private lemma val_unit_of_sub_lt_one {v : New.FinPlace F} {e : New.LocField v} (he : Valued.v (e - 1) < 1) : Valued.v e = 1 :=
  le_antisymm (by rw [show e = 1 + (e - 1) by ring]; exact Valued.v.map_add_le (by rw [map_one]) he.le) <| not_lt.mp fun hlt ↦ by have h1 : Valued.v (1 : New.LocField v) < 1 := (by rw [show (1 : New.LocField v) = e - (e - 1) by ring]; exact Valued.v.map_sub_lt hlt he); rw [map_one] at h1; exact lt_irrefl _ h1
private lemma v_add_eq_right_of_lt {v : New.FinPlace F} {a b : New.LocField v} (h : Valued.v a < Valued.v b) : Valued.v (a + b) = Valued.v b :=
  le_antisymm (Valued.v.map_add_le h.le le_rfl) <| not_lt.mp fun hlt ↦ (lt_of_le_of_lt (by simpa [show a + b - a = b by ring] using Valued.v.map_sub_le (le_max_left (Valued.v (a + b)) (Valued.v a)) (le_max_right _ _)) (max_lt hlt h)).false

private lemma prod_proIwahori_mul_diagUt_val (v₁ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m) (k : Fin m → GL (Fin 2) (New.LocField v₁)) (hk : ∀ i, k i ∈ New.proIwahori) :
    let X := (List.ofFn fun i : Fin m ↦ k i * TauCeti.diagGL ![New.uniformizer v₁, (New.uniformizer v₁)⁻¹]).prod; Valued.v (X.val 1 0) < Valued.v (X.val 1 1) ∧ 1 < Valued.v (X.val 1 1) := by
  let ϖ := New.uniformizer v₁; have hinv_gt : 1 < Valued.v (ϖ⁻¹ : (New.LocField v₁)ˣ).val := by simp [ϖ, New.v_uniformizer, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  have hstep (X q : GL (Fin 2) (New.LocField v₁)) (hx1 : Valued.v (X.val 1 0) < Valued.v (X.val 1 1)) (hx2 : 1 < Valued.v (X.val 1 1)) (hq : q ∈ New.proIwahori) :
      let Y := X * (q * TauCeti.diagGL ![ϖ, ϖ⁻¹]); Valued.v (Y.val 1 0) < Valued.v (Y.val 1 1) ∧ 1 < Valued.v (Y.val 1 1) := by
    have hq' := New.mem_proIwahori.mp hq; have he11 := val_unit_of_sub_lt_one (hq'.2.2 1)
    have hY10 : (X * (q * TauCeti.diagGL ![ϖ, ϖ⁻¹])).val 1 0 = (X.val 1 0 * q.val 0 0 + X.val 1 1 * q.val 1 0) * ϖ.val := by rw [Units.val_mul, Units.val_mul, diagGL_two_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hY11 : (X * (q * TauCeti.diagGL ![ϖ, ϖ⁻¹])).val 1 1 = (X.val 1 0 * q.val 0 1 + X.val 1 1 * q.val 1 1) * (ϖ⁻¹ : _).val := by rw [Units.val_mul, Units.val_mul, diagGL_two_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hv11 : Valued.v ((X * (q * TauCeti.diagGL ![ϖ, ϖ⁻¹])).val 1 1) = Valued.v (X.val 1 1) * Valued.v (ϖ⁻¹ : _).val := by rw [hY11, map_mul, v_add_eq_right_of_lt (by rw [map_mul, map_mul, he11, mul_one]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hq'.1 0 1)) hx1), map_mul, he11, mul_one]
    have hge : Valued.v (X.val 1 1) ≤ Valued.v ((X * (q * TauCeti.diagGL ![ϖ, ϖ⁻¹])).val 1 1) := hv11 ▸ le_mul_of_one_le_right zero_le hinv_gt.le
    refine ⟨?_, lt_of_lt_of_le hx2 hge⟩; rw [hY10, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (v_uniformizer_lt_one v₁).le) <| lt_of_lt_of_le (Valued.v.map_add_lt (lt_of_le_of_lt (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (hq'.1 0 0)) hx1) (by rw [map_mul]; simpa using mul_lt_mul_of_pos_left (hq'.2.1 1 0 (by decide)) (zero_lt_one.trans hx2))) hge
  induction m with | zero => omega | succ m ih => cases m with
    | zero =>
      have hk0 := New.mem_proIwahori.mp (hk 0); have he := val_unit_of_sub_lt_one (hk0.2.2 1); simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rw [show ((k 0 * TauCeti.diagGL ![ϖ, ϖ⁻¹]).val 1 0) = (k 0).val 1 0 * ϖ.val by rw [Units.val_mul, diagGL_two_val]; simp [Matrix.mul_apply, Fin.sum_univ_two],
        show ((k 0 * TauCeti.diagGL ![ϖ, ϖ⁻¹]).val 1 1) = (k 0).val 1 1 * (ϖ⁻¹ : _).val by rw [Units.val_mul, diagGL_two_val]; simp [Matrix.mul_apply, Fin.sum_univ_two], map_mul, map_mul, he, one_mul]
      exact ⟨lt_trans (mul_lt_one_of_lt_of_le (hk0.2.1 1 0 (by decide)) (v_uniformizer_lt_one v₁).le) hinv_gt, hinv_gt⟩
    | succ m => rw [List.ofFn_succ', List.prod_concat]; exact hstep _ (k (Fin.last _)) (ih (by omega) _ fun i ↦ hk i.castSucc).1 (ih (by omega) _ fun i ↦ hk i.castSucc).2 (hk (Fin.last _))

/-- **No central intersection (`K7`)**: for `m ≥ 1`, no central `g⁻¹ * γ_ad * g` lies in `K_p · h · K_p`. -/
theorem carayolUt_pow_no_central_intersection (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (K : Subgroup D.QuatAdelic) {m : ℕ} (hm : 1 ≤ m) {k : Fin m → D.QuatAdelic} (hk : ∀ i, k i ∈ carayolProIwahoriAt D v₁ φ₁ K) (γ : Fˣ) (g : D.QuatAdelic) :
    let K_p := carayolProIwahoriAt D v₁ φ₁ K; let t := D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁)⁻¹
    let h := (List.ofFn fun i : Fin m ↦ k i * t).prod; let γ_ad : D.QuatAdelic := D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom γ)
    g⁻¹ * γ_ad * g ∉ DoubleCoset.doubleCoset h (K_p : Set D.QuatAdelic) K_p := by
  intro K_p t h γ_ad hmem; obtain ⟨u₁, hu₁, u₂, hu₂, h_eq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have hgt : 1 < Valued.v ((carayolLocalMatrixAt D v₁ φ₁ h).val 1 1) := by
    rw [show carayolLocalMatrixAt D v₁ φ₁ h = (List.ofFn fun i : Fin m ↦ carayolLocalMatrixAt D v₁ φ₁ (k i) * TauCeti.diagGL ![New.uniformizer v₁, (New.uniformizer v₁)⁻¹]).prod by simp only [h, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, t, localMatrixAt_diagAtPlace]]
    exact (prod_proIwahori_mul_diagUt_val v₁ m hm _ fun i ↦ (hk i).2).2
  have h_cent : carayolLocalMatrixAt D v₁ φ₁ (g⁻¹ * γ_ad * g) = Units.map (algebraMap (New.LocField v₁) (Matrix (Fin 2) (Fin 2) (New.LocField v₁))).toMonoidHom (Units.map (algebraMap F (New.LocField v₁)).toMonoidHom γ) := by
    have hγ_cent : Commute γ_ad g := Units.ext <| by have : (γ_ad : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) γ.1) := (by ext <;> simp [γ_ad, QuatAlg.diagEmb, quatMap]); rw [Units.val_mul, Units.val_mul, this]; exact Algebra.commutes _ _
    rw [show g⁻¹ * γ_ad * g = γ_ad by rw [mul_assoc, hγ_cent.eq, ← mul_assoc, inv_mul_cancel, one_mul]]; apply Units.ext; change φ₁ (D.evalAt v₁ γ_ad).val = _
    rw [show (D.evalAt v₁ γ_ad).val = algebraMap (New.LocField v₁) (D.atFinPlace v₁) (algebraMap F (New.LocField v₁) γ.1) from QuaternionAlgebra.ext rfl (by simp [γ_ad, QuatAlg.evalAt, QuatAlg.diagEmb, quatMap]; rfl) (by simp [γ_ad, QuatAlg.evalAt, QuatAlg.diagEmb, quatMap]; rfl) (by simp [γ_ad, QuatAlg.evalAt, QuatAlg.diagEmb, quatMap]; rfl), φ₁.commutes]; rfl
  have hdet_pro (q : GL (Fin 2) (New.LocField v₁)) (hq : q ∈ New.proIwahori) : Valued.v q.val.det = 1 := by
    have hq' := New.mem_proIwahori.mp hq; refine val_unit_of_sub_lt_one ?_; rw [Matrix.det_fin_two, show q.val 0 0 * q.val 1 1 - q.val 0 1 * q.val 1 0 - 1 = (q.val 0 0 - 1) * q.val 1 1 + (q.val 1 1 - 1) - q.val 0 1 * q.val 1 0 by ring]
    exact Valued.v.map_sub_lt (Valued.v.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (hq'.2.2 0) (hq'.1 1 1)) (hq'.2.2 1)) (by rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le (hq'.2.1 1 0 (by decide)) (hq'.1 0 1))
  have hdet_h_fn : ∀ (n : ℕ) (k' : Fin n → D.QuatAdelic), (∀ i, k' i ∈ K_p) → Valued.v ((carayolLocalMatrixAt D v₁ φ₁ (List.ofFn fun i : Fin n ↦ k' i * t).prod).val.det) = 1 := by
    intro n; induction n with | zero => intro _ _; simp | succ n ih => intro k' hk'; rw [List.ofFn_succ', List.prod_concat, map_mul, Units.val_mul, Matrix.det_mul, map_mul, ih _ fun i ↦ hk' i.castSucc, one_mul, map_mul, Units.val_mul, Matrix.det_mul, map_mul, hdet_pro _ (hk' _).2, one_mul, localMatrixAt_diagAtPlace, diagGL_two_val, Matrix.det_fin_two]; simp
  have hval_γ : Valued.v (algebraMap F (New.LocField v₁) γ.1) = 1 := by
    have hsq : Valued.v (algebraMap F (New.LocField v₁) γ.1) ^ 2 = 1 := by
      have hdet_sc : Valued.v ((carayolLocalMatrixAt D v₁ φ₁ (g⁻¹ * γ_ad * g)).val.det) = 1 := by rw [show carayolLocalMatrixAt D v₁ φ₁ (g⁻¹ * γ_ad * g) = carayolLocalMatrixAt D v₁ φ₁ u₁ * carayolLocalMatrixAt D v₁ φ₁ h * carayolLocalMatrixAt D v₁ φ₁ u₂ by rw [← map_mul, ← map_mul, h_eq]]; dsimp only [h]; simp [hdet_pro _ hu₁.2, hdet_pro _ hu₂.2, hdet_h_fn m k hk]
      simpa [h_cent, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, sq] using hdet_sc
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt' <;> [exact (by rw [sq]; exact mul_lt_one_of_lt_of_le hlt hlt.le : Valued.v (algebraMap F (New.LocField v₁) γ.1) ^ 2 < 1).ne hsq; exact (one_lt_pow₀ hgt' (by decide) : 1 < Valued.v (algebraMap F (New.LocField v₁) γ.1) ^ 2).ne' hsq]
  have hM_eq : carayolLocalMatrixAt D v₁ φ₁ h = (carayolLocalMatrixAt D v₁ φ₁ u₁)⁻¹ * carayolLocalMatrixAt D v₁ φ₁ (g⁻¹ * γ_ad * g) * (carayolLocalMatrixAt D v₁ φ₁ u₂)⁻¹ := by rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, h_eq]; congr 1; group
  have vmul {A B : Matrix (Fin 2) (Fin 2) (New.LocField v₁)} (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j : Fin 2) : Valued.v ((A * B) i j) ≤ 1 := by rw [Matrix.mul_apply]; exact Valued.v.map_sum_le fun k _ ↦ by rw [Valued.v.map_mul]; exact mul_le_one' (hA i k) (hB k j)
  exact absurd (by rw [hM_eq, Units.val_mul, Units.val_mul]; exact vmul (vmul (New.mem_proIwahori.mp (New.proIwahori.inv_mem hu₁.2)).1 (fun i j ↦ by rw [h_cent]; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, hval_γ.le])) (New.mem_proIwahori.mp (New.proIwahori.inv_mem hu₂.2)).1 1 1) (not_le_of_gt hgt)
end NoCentralIntersection

section OldspaceInvertibility
variable {F : Type} [Field F] [NumberField F]

/-- Right translation on `UpperHalfPlane → D.QuatAdelic → V`. -/
def indefQuatRightTranslate {D : QuatAlg F} {V : Type*} [AddCommGroup V] [Module ℂ V] (h : D.QuatAdelic) : (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) where
  toFun f z := quatRightTranslate h (f z); map_add' _ _ := funext fun _ ↦ map_add (quatRightTranslate h) _ _; map_smul' c f := funext fun z ↦ map_smul (quatRightTranslate h) c (f z)
private lemma quatAdelic_ext' {D : QuatAlg F} {x y : D.QuatAdelic} (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))
private def upperUniGL {R : Type*} [CommRing R] (b : R) : GL (Fin 2) R := ⟨!![1, b; 0, 1], !![1, -b; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
private lemma upperUniGL_mem_proIwahori {v : New.FinPlace F} (b : New.LocInt v) : upperUniGL (b : New.LocField v) ∈ New.proIwahori :=
  New.mem_proIwahori.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [upperUniGL]; exact b.prop, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [upperUniGL] at hij ⊢, fun i ↦ by fin_cases i <;> simp [upperUniGL]⟩
private def resSec (v : New.FinPlace F) : New.ResField v → New.LocInt v := Function.surjInv IsLocalRing.residue_surjective
private lemma residue_resSec (v : New.FinPlace F) (r : New.ResField v) : IsLocalRing.residue (New.LocInt v) (resSec v r) = r := Function.surjInv_eq IsLocalRing.residue_surjective r
private lemma resSec_eq_of_val_sub_lt_one {v : New.FinPlace F} {r₁ r₂ : New.ResField v} (h : Valued.v ((resSec v r₂ : New.LocField v) - resSec v r₁) < 1) : r₁ = r₂ := by
  have h0 : IsLocalRing.residue (New.LocInt v) (resSec v r₂ - resSec v r₁) = 0 := New.residue_eq_zero_iff_valuation_lt_one.mpr (by simpa using h); rw [map_sub, residue_resSec, residue_resSec, sub_eq_zero] at h0; exact h0.symm
private lemma resSec_sub_mul_lt_one {v : New.FinPlace F} (c e : New.LocInt v) (he : Valued.v e.val = 1) : ∃ r : New.ResField v, Valued.v (c.val - (resSec v r : New.LocField v) * e.val) < 1 := by
  have he0 : e.val ≠ 0 := (fun h ↦ by simp [h] at he); have hce : Valued.v (c.val * e.val⁻¹) ≤ 1 := by rw [map_mul, map_inv₀, he, inv_one, mul_one]; exact New.mem_LocInt.mp c.prop
  let r := IsLocalRing.residue (New.LocInt v) ⟨c.val * e.val⁻¹, hce⟩; refine ⟨r, ?_⟩
  have hlt := New.residue_eq_zero_iff_valuation_lt_one.mp (by simp [r, RingHom.map_sub, residue_resSec] : IsLocalRing.residue (New.LocInt v) (⟨c.val * e.val⁻¹, hce⟩ - resSec v r) = 0)
  rw [show c.val - (resSec v r : New.LocField v) * e.val = (c.val * e.val⁻¹ - resSec v r) * e.val by field_simp [he0], map_mul, he, mul_one]; exact hlt
private lemma proIwahori_mem_K' (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v₁ φ₁) {M : GL (Fin 2) (New.LocField v₁)} (hM : M ∈ New.proIwahori) : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M) ∈ carayolProIwahoriAt D v₁ φ₁ K := by
  obtain ⟨M₀, hM₀⟩ := proIwahori_mem_localIntGL hM; exact ⟨(congrArg (fun X ↦ D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom X) ∈ K) hM₀).mp (hmax.1 M₀), by change carayolLocalMatrixAt D v₁ φ₁ _ ∈ New.proIwahori; rw [localMatrixAt_single]; exact hM⟩
private lemma mem_K_of_localIntGL_of_eq_off (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v₁ φ₁) {y k : D.QuatAdelic} (hk : k ∈ K) (hoff : ∀ w ≠ v₁, D.evalAt w y = D.evalAt w k) (hloc : carayolLocalMatrixAt D v₁ φ₁ y ∈ New.localIntGL (Fin 2) v₁) : y ∈ K := by
  have single_mem {x : D.QuatAdelic} (hx : carayolLocalMatrixAt D v₁ φ₁ x ∈ New.localIntGL (Fin 2) v₁) : D.singleQuatUnit v₁ (D.evalAt v₁ x) ∈ K := by obtain ⟨M₀, hM₀⟩ := hx; exact (congrArg (D.singleQuatUnit v₁) ((units_map_symm_self D v₁ φ₁ _).symm.trans (congrArg (Units.map φ₁.symm.toMonoidHom) hM₀.symm))) ▸ hmax.1 M₀
  have hy_eq : y = D.singleQuatUnit v₁ (D.evalAt v₁ y) * ((D.singleQuatUnit v₁ (D.evalAt v₁ k))⁻¹ * k) := quatAdelic_ext' fun w ↦ by
    rcases eq_or_ne w v₁ with rfl | hw <;> [simp [evalAt_singleQuatUnit_self']; simp [hoff w hw, evalAt_singleQuatUnit_ne' D hw]]
  exact hy_eq ▸ K.mul_mem (single_mem hloc) (K.mul_mem (K.inv_mem (single_mem (hmax.2 k hk))) hk)

private lemma indefQuatHecke_upper_eq_sum (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v₁ φ₁) (d : (New.LocField v₁)ˣ) (hd_le : Valued.v (New.uniformizer v₁).val * (Valued.v d.val)⁻¹ ≤ 1)
    {ι : Type*} [Fintype ι] (b : ι → New.LocInt v₁) (hb_inj : ∀ i j, i ≠ j → ¬ Valued.v ((New.uniformizer v₁).val⁻¹ * d.val * ((b j : New.LocField v₁) - b i)) ≤ 1)
    (hb_cov : ∀ c e : New.LocInt v₁, Valued.v e.val = 1 → ∃ i, Valued.v ((New.uniformizer v₁).val⁻¹ * d.val * (c.val - (b i : New.LocField v₁) * e.val)) ≤ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : UpperHalfPlane → D.QuatAdelic → V) (hfK : ∀ u ∈ carayolProIwahoriAt D v₁ φ₁ K, ∀ z g, f z (g * u) = f z g) :
    let K' := carayolProIwahoriAt D v₁ φ₁ K; let rep (i : ι) := D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (upperUniGL (b i : New.LocField v₁) * TauCeti.diagGL ![New.uniformizer v₁, d]))
    (∀ z g, indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) d) K' f z g = ∑ i : ι, f z (g * rep i)) ∧ (∀ u ∈ K', ∀ z g, indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) d) K' f z (g * u) = indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) d) K' f z g) := by
  let K' := carayolProIwahoriAt D v₁ φ₁ K; let ϖ := New.uniformizer v₁; let g₀ := D.diagAtPlace v₁ φ₁ ϖ d
  let reps (i : ι) := D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (upperUniGL (b i : New.LocField v₁) * TauCeti.diagGL ![ϖ, d]))
  have hmem (i : ι) : reps i ∈ DoubleCoset.doubleCoset g₀ (K' : Set D.QuatAdelic) K' := DoubleCoset.mem_doubleCoset.mpr ⟨_, proIwahori_mem_K' D v₁ φ₁ hmax (upperUniGL_mem_proIwahori (b i)), 1, K'.one_mem, by simp [reps, g₀, QuatAlg.diagAtPlace, map_mul]⟩
  have hinj : Function.Injective fun i ↦ (reps i : D.QuatAdelic ⧸ K') := fun i j hq ↦ by
    by_contra hne; have hev : (carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * reps j)).val 0 1 = ϖ.val⁻¹ * d.val * ((b j : New.LocField v₁) - b i) := by
      simp only [reps, map_mul, map_inv, localMatrixAt_single, _root_.mul_inv_rev, diagGL_two_inv, Units.val_mul, diagGL_two_val]; simp [upperUniGL, Matrix.mul_apply, Fin.sum_univ_two]; ring
    exact hb_inj i j hne (hev ▸ (New.mem_proIwahori.mp (QuotientGroup.eq.mp hq).2).1 0 1)
  have hcover : ∀ k ∈ K', ∃ i, (reps i : D.QuatAdelic ⧸ K') = ((k * g₀ : D.QuatAdelic) : D.QuatAdelic ⧸ K') := fun k hk ↦ by
    obtain ⟨hk_int, hk_below, hk_diag⟩ := New.mem_proIwahori.mp hk.2; let M := carayolLocalMatrixAt D v₁ φ₁ k
    obtain ⟨i, hi_cov⟩ := hb_cov ⟨M.val 0 1, hk_int 0 1⟩ ⟨M.val 1 1, hk_int 1 1⟩ (val_unit_of_sub_lt_one (hk_diag 1))
    have hmat : (carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * (k * g₀))).val = !![M.val 0 0 - (b i : New.LocField v₁) * M.val 1 0, ϖ.val⁻¹ * d.val * (M.val 0 1 - (b i : New.LocField v₁) * M.val 1 1); ϖ.val * d.val⁻¹ * M.val 1 0, M.val 1 1] := by
      refine funext fun p ↦ funext fun q ↦ ?_; simp only [reps, g₀, map_mul, map_inv, localMatrixAt_single, localMatrixAt_diagAtPlace, _root_.mul_inv_rev, diagGL_two_inv, Units.val_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, upperUniGL, diagGL_two_val]; fin_cases p <;> fin_cases q <;> dsimp only <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M] <;>
        [linear_combination (M.val 0 0 - (b i : New.LocField v₁) * M.val 1 0) * inv_mul_cancel₀ (Units.ne_zero ϖ); ring; ring; linear_combination M.val 1 1 * inv_mul_cancel₀ (Units.ne_zero d)]
    have h10 : Valued.v ((carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * (k * g₀))).val 1 0) < 1 := by rw [hmat]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_inv₀]; rw [mul_comm]; exact mul_lt_one_of_lt_of_le (hk_below 1 0 (by decide)) hd_le
    have hv_loc : carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * (k * g₀)) ∈ New.proIwahori := New.mem_proIwahori.mpr
      ⟨fun p q ↦ by fin_cases p <;> fin_cases q <;> [exact (by rw [hmat]; simpa using Valued.v.map_sub_le (hk_int 0 0) (by simpa [map_mul] using mul_le_one' (b i).prop (hk_int 1 0))); exact (by rw [hmat]; exact hi_cov); exact h10.le; exact (by rw [hmat]; exact hk_int 1 1)],
       fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp only [Fin.lt_def] at hpq <;> first | exact h10 | contradiction,
       fun p ↦ by fin_cases p <;> [(rw [hmat]; simp [show M.val 0 0 - (b i : New.LocField v₁) * M.val 1 0 - 1 = (M.val 0 0 - 1) - (b i : New.LocField v₁) * M.val 1 0 by ring]; exact Valued.v.map_sub_lt (hk_diag 0) (by rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le (hk_below 1 0 (by decide)) (b i).prop)); (rw [hmat]; exact hk_diag 1)]⟩
    exact ⟨i, QuotientGroup.eq.mpr ⟨mem_K_of_localIntGL_of_eq_off D v₁ φ₁ hmax hk.1 (fun w hw ↦ by simp [reps, g₀, QuatAlg.diagAtPlace, map_mul, map_inv, evalAt_singleQuatUnit_ne' D hw]) (proIwahori_mem_localIntGL hv_loc), hv_loc⟩⟩
  choose ψ hψ using fun w : DoubleCoset.DecompQuotient K' K' g₀ ↦ hcover w.out w.out.2
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h ↦ DoubleCoset.mk_out_mul_injective K' K' g₀ ((hψ w₁).symm.trans ((congrArg (fun i ↦ (reps i : D.QuatAdelic ⧸ K')) h).trans (hψ w₂)))
  have hψ_surj : Function.Surjective ψ := fun i ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp (hmem i); let w : DoubleCoset.DecompQuotient K' K' g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩; obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul _ (⟨k₁, hk₁⟩ : K')
    have hq : ((w.out : D.QuatAdelic) * g₀ : D.QuatAdelic ⧸ K') = reps i := by rw [QuotientGroup.eq, heq, show (w.out : D.QuatAdelic) = k₁ * n by simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn, show (k₁ * (n : D.QuatAdelic) * g₀)⁻¹ * (k₁ * g₀ * k₂) = (g₀⁻¹ * (n : D.QuatAdelic) * g₀)⁻¹ * k₂ by group]; exact K'.mul_mem (K'.inv_mem (DoubleCoset.conj_mem_of_stabilizer g₀ n)) hk₂
    exact ⟨w, hinj ((hψ w).trans hq)⟩
  have : Finite (DoubleCoset.DecompQuotient K' K' g₀) := Finite.of_injective ψ hψ_inj; let : Fintype (DoubleCoset.DecompQuotient K' K' g₀) := Fintype.ofFinite _
  have hsum (z : UpperHalfPlane) (g : D.QuatAdelic) : indefQuatHeckeOp g₀ K' f z g = ∑ i : ι, f z (g * reps i) := by
    change (quatHeckeOp g₀ K' (f z)) g = ∑ i : ι, f z (g * reps i); rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
    refine Fintype.sum_bijective ψ ⟨hψ_inj, hψ_surj⟩ _ _ fun w ↦ ?_; have hu : (reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g₀) ∈ K' := QuotientGroup.eq.mp (hψ w)
    change f z (g * ((w.out : D.QuatAdelic) * g₀)) = f z (g * reps (ψ w)); rw [show (w.out : D.QuatAdelic) * g₀ = reps (ψ w) * ((reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g₀)) by group, ← mul_assoc, hfK _ hu]
  refine ⟨hsum, fun u hu z g ↦ ?_⟩; rw [hsum z (g * u), hsum z g]
  choose σ hσ using fun i : ι ↦ show ∃ j : ι, (reps j)⁻¹ * (u * reps i) ∈ K' by obtain ⟨j, hj⟩ := hcover _ (K'.mul_mem hu (proIwahori_mem_K' D v₁ φ₁ hmax (upperUniGL_mem_proIwahori (b i)))); exact ⟨j, QuotientGroup.eq.mp (by simpa [reps, g₀, QuatAlg.diagAtPlace, map_mul, mul_assoc] using hj)⟩
  exact Fintype.sum_bijective σ (Finite.injective_iff_bijective.mp fun i j hij ↦ hinj <| QuotientGroup.eq.mpr <| by rw [show (reps i)⁻¹ * reps j = ((reps (σ i))⁻¹ * (u * reps i))⁻¹ * ((reps (σ i))⁻¹ * (u * reps j)) by group]; exact K'.mul_mem (K'.inv_mem (hσ i)) (hij ▸ hσ j)) _ _ fun i ↦ by rw [show g * u * reps i = g * reps (σ i) * ((reps (σ i))⁻¹ * (u * reps i)) by group, hfK _ (hσ i)]

theorem carayol_aS_ne_zero [NumberField.IsTotallyReal F] {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} (v₁ : New.FinPlace F)
    (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) {f_D : IndefQuatFn D τ₀ w} (hf_ne : f_D ≠ 0) {a_S : ℂ} (ha_S : ∀ z : UpperHalfPlane, quatRightTranslate (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁)) (f_D z) = a_S • f_D z) : a_S ≠ 0 :=
  fun h0 ↦ hf_ne <| by ext z g i; simpa [quatRightTranslate, mul_assoc, h0] using congrFun (congrFun (ha_S z) (g * (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁))⁻¹)) i

theorem diagAtPlace_one_varpi_mem_proIwahori_forms [NumberField.IsTotallyReal F] {D : QuatAlg F} {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀} {w : QuatWeight F}
    {K : Subgroup D.QuatAdelic} (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) (hmax : IsMaximalCompactAt D K v₁ φ₁)
    {f_D : IndefQuatFn D τ₀ w} (hf_mem : f_D ∈ IndefQuatForms D τ₀ hsplit w K) : indefQuatRightTranslate (D.diagAtPlace v₁ φ₁ 1 (New.uniformizer v₁)) f_D ∈ IndefQuatForms D τ₀ hsplit w (carayolProIwahoriAt D v₁ φ₁ K) := by
  let g₁ := D.diagAtPlace v₁ φ₁ 1 (New.uniformizer v₁); let ϖ := New.uniformizer v₁
  refine ⟨fun γ hγ g z ↦ by simpa [indefQuatRightTranslate, quatRightTranslate, mul_assoc] using hf_mem.1 γ hγ (g * g₁) z, fun u hu z g ↦ ?_, fun g i ↦ hf_mem.2.2 (g * g₁) i⟩
  have hint_fn (x : D.QuatAdelic) (hx : carayolLocalMatrixAt D v₁ φ₁ x ∈ New.proIwahori) (i j : Fin 2) : Valued.v ((carayolLocalMatrixAt D v₁ φ₁ (g₁⁻¹ * x * g₁)).val i j) ≤ 1 := by
    have hpx := New.mem_proIwahori.mp hx
    have hmat : (carayolLocalMatrixAt D v₁ φ₁ (g₁⁻¹ * x * g₁)).val = !![(carayolLocalMatrixAt D v₁ φ₁ x).val 0 0, ϖ.val * (carayolLocalMatrixAt D v₁ φ₁ x).val 0 1; ϖ.val⁻¹ * (carayolLocalMatrixAt D v₁ φ₁ x).val 1 0, (carayolLocalMatrixAt D v₁ φ₁ x).val 1 1] := by
      refine funext fun a ↦ funext fun b ↦ ?_; simp only [map_mul, map_inv, g₁, localMatrixAt_diagAtPlace, diagGL_two_inv, Units.val_mul]; simp only [Matrix.mul_apply, Fin.sum_univ_two, diagGL_two_val]
      fin_cases a <;> fin_cases b <;> dsimp only <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> [(dsimp [ϖ]; ring); (left; rfl); linear_combination ((carayolLocalMatrixAt D v₁ φ₁ x).val 1 1) * inv_mul_cancel₀ (Units.ne_zero (New.uniformizer v₁))]
    rw [hmat]; fin_cases i <;> fin_cases j <;> [exact hpx.1 0 0; exact (by change Valued.v (ϖ.val * (carayolLocalMatrixAt D v₁ φ₁ x).val 0 1) ≤ 1; rw [map_mul]; exact mul_le_one' (v_uniformizer_lt_one v₁).le (hpx.1 0 1)); exact (by change Valued.v (ϖ.val⁻¹ * (carayolLocalMatrixAt D v₁ φ₁ x).val 1 0) ≤ 1; exact New.v_uniformizer_inv_mul_le_one_iff.mpr (hpx.2.1 1 0 (by decide))); exact hpx.1 1 1]
  have hconj_K : g₁⁻¹ * u * g₁ ∈ K := mem_K_of_localIntGL_of_eq_off D v₁ φ₁ hmax hu.1 (fun w hw ↦ by simp [g₁, QuatAlg.diagAtPlace, map_mul, map_inv, evalAt_singleQuatUnit_ne' D hw])
    (New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (hint_fn u hu.2 i j), fun i j ↦ New.mem_LocInt.mpr (by rw [show (carayolLocalMatrixAt D v₁ φ₁ (g₁⁻¹ * u * g₁))⁻¹ = carayolLocalMatrixAt D v₁ φ₁ (g₁⁻¹ * u⁻¹ * g₁) by simp [map_mul, map_inv, mul_assoc]]; exact hint_fn u⁻¹ (New.proIwahori.inv_mem hu.2) i j)⟩)
  change f_D z (g * u * g₁) = f_D z (g * g₁); rw [show g * u * g₁ = (g * g₁) * (g₁⁻¹ * u * g₁) by group]; exact hf_mem.2.1 _ hconj_K z (g * g₁)

/-- On `IndefQuatForms D τ₀ hsplit w K'`, `U_{v₁} f_D = a_T • f_D - f_D''`, `U_{v₁} f_D'' = (v₁.q * a_S) • f_D`, and `S_{v₁} (U_t f) = U_{v₁} (U_{v₁} f)`. Hence `(U_t ∘ P)` is NOT nilpotent. -/
theorem carayol_not_isNilpotent_ut_comp [NumberField.IsTotallyReal F] {D : QuatAlg F} {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀} {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) (hmax : IsMaximalCompactAt D K v₁ φ₁)
    {f_D : IndefQuatFn D τ₀ w} (hf_mem : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0) {a_T a_S : ℂ} (ha_T : indefQuatHeckeT D v₁ φ₁ K f_D = a_T • f_D)
    (ha_S : ∀ z : UpperHalfPlane, quatRightTranslate (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁)) (f_D z) = a_S • f_D z) :
    let K' := carayolProIwahoriAt D v₁ φ₁ K; let f_D'' := indefQuatRightTranslate (D.diagAtPlace v₁ φ₁ 1 (New.uniformizer v₁)) f_D
    let U₁ := indefQuatHeckeT D v₁ φ₁ K' (V := IndefWeightSpace F τ₀ w); let U_t := indefQuatHeckeUt D v₁ φ₁ K' (V := IndefWeightSpace F τ₀ w)
    (U₁ f_D = a_T • f_D - f_D'') ∧ (U₁ f_D'' = ((v₁.q : ℂ) * a_S) • f_D) ∧ (∀ f, (∀ u ∈ K', ∀ z g, f z (g * u) = f z g) → quatSphericalS D v₁ φ₁ (U_t f) = U₁ (U₁ f)) ∧
    (∀ m : ℕ, (U_t ^ m) f_D ≠ 0) ∧ (∀ (P : (UpperHalfPlane → D.QuatAdelic → IndefWeightSpace F τ₀ w) →ₗ[ℂ] _), P f_D = f_D → P f_D'' = f_D'' → ¬ IsNilpotent (U_t ∘ₗ P)) := by
  intro K' f_D'' U₁ U_t; let ϖ := New.uniformizer v₁; let : Fintype (New.ResField v₁) := Fintype.ofFinite _
  have hf_K' : ∀ u ∈ K', ∀ z g, f_D z (g * u) = f_D z g := fun u hu ↦ hf_mem.2.1 u (carayolProIwahoriAt_le _ _ _ _ hu)
  have hf''_K' := (diagAtPlace_one_varpi_mem_proIwahori_forms v₁ φ₁ hmax hf_mem).2.1
  have hU1 (f : IndefQuatFn D τ₀ w) (hfK : ∀ u ∈ K', ∀ z g, f z (g * u) = f z g) :
      (∀ z g, U₁ f z g = ∑ r : New.ResField v₁, f z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (upperUniGL (resSec v₁ r : New.LocField v₁) * TauCeti.diagGL ![ϖ, 1])))) ∧ (∀ u ∈ K', ∀ z g, U₁ f z (g * u) = U₁ f z g) :=
    indefQuatHecke_upper_eq_sum D v₁ φ₁ hmax (1 : (New.LocField v₁)ˣ) (by rw [Units.val_one, map_one, inv_one, mul_one]; exact (v_uniformizer_lt_one v₁).le) (resSec v₁)
      (fun r₁ r₂ hne hle ↦ hne <| resSec_eq_of_val_sub_lt_one <| by rw [show (resSec v₁ r₂ : New.LocField v₁) - resSec v₁ r₁ = ϖ.val * (ϖ.val⁻¹ * 1 * (resSec v₁ r₂ - resSec v₁ r₁)) by field_simp [ϖ.ne_zero], map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one v₁) hle)
      (fun c e he ↦ by obtain ⟨r, hr⟩ := resSec_sub_mul_lt_one c e he; exact ⟨r, by simpa using New.v_uniformizer_inv_mul_le_one_iff.mpr hr⟩) f hfK
  have hU1_fD : U₁ f_D = a_T • f_D - f_D'' := by
    let L_inf : CarayolDim1Subspace v₁ := ⟨Submodule.span _ {![0, 1]}, finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 1))⟩
    let L_r (r : New.ResField v₁) : CarayolDim1Subspace v₁ := ⟨Submodule.span _ {![1, -r]}, finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))⟩
    have hL_ne (r) : L_inf ≠ L_r r := fun h ↦ by have hmem : (![1, -r] : Fin 2 → New.ResField v₁) ∈ L_inf.1 := (congrArg Subtype.val h : L_inf.1 = (L_r r).1) ▸ Submodule.subset_span (Set.mem_singleton _); obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; exact absurd (by simpa using congrFun hc 0 : (0 : New.ResField v₁) = 1) zero_ne_one
    have hL_inj : Function.Injective L_r := fun r₁ r₂ h ↦ by have hmem : (![1, -r₂] : Fin 2 → New.ResField v₁) ∈ (L_r r₁).1 := (congrArg Subtype.val h : (L_r r₁).1 = (L_r r₂).1) ▸ Submodule.subset_span (Set.mem_singleton _); obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; simpa [show c = 1 by simpa using congrFun hc 0] using congrFun hc 1
    have hL_surj : Function.Surjective fun o : Option (New.ResField v₁) ↦ match o with | none => L_inf | some r => L_r r := fun L ↦ by
      obtain ⟨v, hv_mem, hv0⟩ : ∃ v ∈ L.1, v ≠ 0 := by by_contra hall; push Not at hall; have : L.1 = ⊥ := eq_bot_iff.mpr hall; have h := L.2; rw [this, finrank_bot] at h; omega
      have hspan : L.1 = Submodule.span (New.ResField v₁) {v} := (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)) (by rw [L.2, finrank_span_singleton hv0])).symm
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
        refine ⟨none, Subtype.ext (hspan.trans <| Submodule.span_singleton_eq_span_singleton.mpr ⟨(Units.mk0 (v 1) h1)⁻¹, funext fun i ↦ by fin_cases i <;> first | (change (v 1)⁻¹ * v 0 = 0; simp [h0]) | exact inv_mul_cancel₀ h1⟩).symm⟩
      · refine ⟨some (-(v 1 / v 0)), Subtype.ext (hspan.trans <| Submodule.span_singleton_eq_span_singleton.mpr ⟨(Units.mk0 (v 0) h0)⁻¹, funext fun i ↦ by fin_cases i <;> first | exact inv_mul_cancel₀ h0 | (change (v 0)⁻¹ * v 1 = -(-(v 1 / v 0)); rw [neg_neg, div_eq_mul_inv, mul_comm])⟩).symm⟩
    have hT_eq : indefQuatHeckeT D v₁ φ₁ K f_D = U₁ f_D + f_D'' := by
      refine funext fun z ↦ funext fun g ↦ ?_; rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v₁ φ₁ hmax f_D hf_mem.2.1 z g, Pi.add_apply, Pi.add_apply, (hU1 f_D hf_K').1 z g]
      let e : Option (New.ResField v₁) ≃ CarayolDim1Subspace v₁ := Equiv.ofBijective _ ⟨fun o₁ o₂ h ↦ by cases o₁ <;> cases o₂ <;> simp at h ⊢; exact absurd h (hL_ne _); exact absurd h.symm (hL_ne _); exact hL_inj h, hL_surj⟩
      rw [← Equiv.sum_comp e, Fintype.sum_option]; dsimp only [e, Equiv.ofBijective_apply]
      have hcoset (L : CarayolDim1Subspace v₁) (x : D.QuatAdelic) (hx_off : ∀ w ≠ v₁, D.evalAt w x = 1) (hx_mem : New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ x)) ∈ New.basicDoubleCoset (Fin 2) v₁ 1)
          (hx_ker : New.residueKer (New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ x))).val = L.1) : f_D z (g * carayolCosetElem D v₁ φ₁ L.1) = f_D z (g * x) := by
        obtain ⟨M₀, hM₀⟩ := (New.mul_inv_mem_localIntGL_iff hx_mem (carayolCosetElem_local_props D v₁ φ₁ L.1).2.1).mpr (hx_ker.trans (carayolCosetElem_local_props D v₁ φ₁ L.1).2.2.symm)
        have hK : x⁻¹ * carayolCosetElem D v₁ φ₁ L.1 ∈ K := (show x⁻¹ * carayolCosetElem D v₁ φ₁ L.1 = D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (New.transposeGL (GeneralLinearGroup.map (New.LocInt v₁).subtype M₀⁻¹))) from quatAdelic_ext' fun w ↦ by
          rcases eq_or_ne w v₁ with rfl | hw
          · have hM_loc : Units.map φ₁.toMonoidHom (D.evalAt w (x⁻¹ * carayolCosetElem D w φ₁ L.1)) = New.transposeGL (GeneralLinearGroup.map (New.LocInt w).subtype M₀⁻¹) := Units.ext <| by convert (congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.valᵀ) (congrArg Inv.inv hM₀)).symm using 1 <;> [simp [New.transposeGL, map_mul, map_inv]; (simp [New.transposeGL, map_inv]; rfl)]
            rw [evalAt_singleQuatUnit_self']; exact (units_map_symm_self D w φ₁ _).symm.trans (congrArg (Units.map φ₁.symm.toMonoidHom) hM_loc)
          · simp [map_mul, map_inv, hx_off w hw, (carayolCosetElem_local_props D v₁ φ₁ L.1).1 w hw, evalAt_singleQuatUnit_ne' D hw]) ▸ hmax.1 (New.transposeGL M₀⁻¹)
        rw [show g * carayolCosetElem D v₁ φ₁ L.1 = (g * x) * (x⁻¹ * carayolCosetElem D v₁ φ₁ L.1) by group]; exact hf_mem.2.1 _ hK z (g * x)
      have hr0 : New.residueOrZero (0 : New.LocField v₁) = 0 := by rw [show (0 : New.LocField v₁) = (0 : New.LocInt v₁).val by rfl, New.residueOrZero_coe, map_zero]
      have hr1 : New.residueOrZero (1 : New.LocField v₁) = 1 := by rw [show (1 : New.LocField v₁) = (1 : New.LocInt v₁).val by rfl, New.residueOrZero_coe, map_one]
      have hrϖ : New.residueOrZero (ϖ.val : New.LocField v₁) = 0 := by rw [show ϖ.val = (⟨ϖ.val, (v_uniformizer_lt_one v₁).le⟩ : New.LocInt v₁).val by rfl, New.residueOrZero_coe]; exact New.residue_eq_zero_iff_valuation_lt_one.mpr (v_uniformizer_lt_one v₁)
      rw [add_comm]; congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ hcoset (L_r r) _ (fun w hw ↦ evalAt_singleQuatUnit_ne' D hw _) ?_ ?_
        · rw [evalAt_singleQuatUnit_self', show Units.map φ₁.toMonoidHom (Units.map φ₁.symm.toMonoidHom _) = _ from Units.ext (φ₁.apply_symm_apply _), New.transposeGL_mem_basicDoubleCoset, ← mul_one (upperUniGL _ * _)]
          refine New.mul_mul_mem_basicDoubleCoset ?_ (proIwahori_mem_localIntGL (upperUniGL_mem_proIwahori (resSec v₁ r))) (New.localIntGL (Fin 2) v₁).one_mem
          rw [show TauCeti.diagGL ![ϖ, 1] = New.diagGL (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then ϖ else 1) by ext i j; fin_cases i <;> fin_cases j <;> simp]; simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v₁) ({0} : Finset (Fin 2))
        · refine SetLike.ext fun v ↦ ?_; rw [evalAt_singleQuatUnit_self', show Units.map φ₁.toMonoidHom (Units.map φ₁.symm.toMonoidHom _) = _ from Units.ext (φ₁.apply_symm_apply _)]
          have hM_r : (New.transposeGL (upperUniGL (resSec v₁ r : New.LocField v₁) * TauCeti.diagGL ![ϖ, 1])).val = !![ϖ.val, 0; (resSec v₁ r : New.LocField v₁), 1] := by refine funext fun i ↦ funext fun j ↦ ?_; simp only [New.val_transposeGL, Matrix.transpose_apply, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp only [upperUniGL, diagGL_two_val]; fin_cases i <;> fin_cases j <;> dsimp only <;> simp
          simp only [New.residueKer, LinearMap.mem_ker, hM_r, L_r, Submodule.mem_span_singleton]; simp [hr0, hr1, hrϖ, New.residueOrZero_coe, residue_resSec, funext_iff, Fin.forall_fin_two]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      · refine hcoset L_inf (D.diagAtPlace v₁ φ₁ 1 ϖ) (fun w hw ↦ evalAt_singleQuatUnit_ne' D hw _) ?_ ?_
        · rw [show New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.diagAtPlace v₁ φ₁ 1 ϖ))) = New.diagGL (fun i : Fin 2 ↦ if i ∈ ({1} : Finset (Fin 2)) then ϖ else 1) by ext i j; fin_cases i <;> fin_cases j <;> simp [QuatAlg.diagAtPlace, evalAt_singleQuatUnit_self']]; simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v₁) ({1} : Finset (Fin 2))
        · refine SetLike.ext fun v ↦ ?_; have hM_inf : (New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.diagAtPlace v₁ φ₁ 1 ϖ)))).val = !![1, 0; 0, ϖ.val] := by refine funext fun i ↦ funext fun j ↦ ?_; simp [QuatAlg.diagAtPlace, evalAt_singleQuatUnit_self', New.transposeGL]; fin_cases i <;> fin_cases j <;> simp
          simp only [New.residueKer, LinearMap.mem_ker, hM_inf, L_inf, Submodule.mem_span_singleton]; simp [hr0, hr1, hrϖ, funext_iff, Fin.forall_fin_two]; exact eq_comm
    rw [ha_T] at hT_eq; exact eq_sub_of_add_eq hT_eq.symm
  have hU1_fD'' : U₁ f_D'' = ((v₁.q : ℂ) * a_S) • f_D := by
    refine funext fun z ↦ funext fun g ↦ ?_; rw [(hU1 f_D'' hf''_K').1 z g]
    have hterm (r : New.ResField v₁) : f_D'' z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (upperUniGL (resSec v₁ r : New.LocField v₁) * TauCeti.diagGL ![ϖ, 1]))) = a_S • f_D z g := by
      have hcomm : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (upperUniGL (resSec v₁ r : New.LocField v₁) * TauCeti.diagGL ![ϖ, 1])) * D.diagAtPlace v₁ φ₁ 1 ϖ = D.diagAtPlace v₁ φ₁ ϖ ϖ * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (upperUniGL (resSec v₁ r : New.LocField v₁))) := by
        simp only [QuatAlg.diagAtPlace, ← map_mul]; congr 2; apply Units.ext; rw [Units.val_mul, Units.val_mul, Units.val_mul, diagGL_two_val, diagGL_two_val, diagGL_two_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [upperUniGL, Matrix.mul_apply, Fin.sum_univ_two]; ring
      change f_D z (g * _ * D.diagAtPlace v₁ φ₁ 1 ϖ) = _; rw [mul_assoc, hcomm, ← mul_assoc, hf_mem.2.1 _ (carayolProIwahoriAt_le _ _ _ _ (proIwahori_mem_K' D v₁ φ₁ hmax (upperUniGL_mem_proIwahori (resSec v₁ r))))]; exact congrFun (ha_S z) g
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, New.card_ResField, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; rfl
  have hUt_rel (f : IndefQuatFn D τ₀ w) (hfK : ∀ u ∈ K', ∀ z g, f z (g * u) = f z g) : quatSphericalS D v₁ φ₁ (U_t f) = U₁ (U₁ f) := by
    have hUt_sum := (indefQuatHecke_upper_eq_sum D v₁ φ₁ hmax ϖ⁻¹ (by simp [ϖ, New.v_uniformizer, ← WithZero.exp_add]) (fun p : New.ResField v₁ × New.ResField v₁ ↦ resSec v₁ p.1 + ⟨ϖ.val, New.mem_LocInt.mpr (v_uniformizer_lt_one v₁).le⟩ * resSec v₁ p.2)
      (fun p₁ p₂ hne hle ↦ hne <| by
        let d₁ : New.LocField v₁ := (resSec v₁ p₂.1 : New.LocField v₁) - resSec v₁ p₁.1; let d₂ : New.LocField v₁ := (resSec v₁ p₂.2 : New.LocField v₁) - resSec v₁ p₁.2
        have hlt_y : Valued.v (ϖ.val⁻¹ * (d₁ + ϖ.val * d₂)) < 1 := New.v_uniformizer_inv_mul_le_one_iff.mp <| (by dsimp only [d₁, d₂]; push_cast; ring : ϖ.val⁻¹ * (ϖ⁻¹ : (New.LocField v₁)ˣ).val * ((resSec v₁ p₂.1 + ⟨ϖ.val, New.mem_LocInt.mpr (v_uniformizer_lt_one v₁).le⟩ * resSec v₁ p₂.2 : New.LocInt v₁) - (resSec v₁ p₁.1 + ⟨ϖ.val, New.mem_LocInt.mpr (v_uniformizer_lt_one v₁).le⟩ * resSec v₁ p₁.2 : New.LocInt v₁)) = ϖ.val⁻¹ * (ϖ.val⁻¹ * (d₁ + ϖ.val * d₂))) ▸ hle
        have hlt_sum : Valued.v (d₁ + ϖ.val * d₂) < 1 := by rw [show d₁ + ϖ.val * d₂ = ϖ.val * (ϖ.val⁻¹ * (d₁ + ϖ.val * d₂)) by field_simp [ϖ.ne_zero], map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one v₁) hlt_y.le
        have h1 : p₁.1 = p₂.1 := resSec_eq_of_val_sub_lt_one <| by have hd2 : Valued.v (ϖ.val * d₂) < 1 := (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one v₁) (Valued.v.map_sub_le (resSec v₁ p₂.2).prop (resSec v₁ p₁.2).prop)); simpa [d₁, d₂] using Valued.v.map_sub_lt hlt_sum hd2
        exact Prod.ext h1 (resSec_eq_of_val_sub_lt_one <| by rw [show d₁ = 0 by simp [d₁, h1], zero_add] at hlt_y; simpa [d₂, ϖ.ne_zero] using hlt_y))
      (fun c e he ↦ by
        obtain ⟨r₀, hr₀⟩ := resSec_sub_mul_lt_one c e he; let y : New.LocField v₁ := ϖ.val⁻¹ * (c.val - (resSec v₁ r₀ : New.LocField v₁) * e.val)
        obtain ⟨r₁, hr₁⟩ := resSec_sub_mul_lt_one ⟨y, New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr hr₀)⟩ e he; refine ⟨(r₀, r₁), ?_⟩; dsimp
        rw [show ϖ.val⁻¹ * (ϖ⁻¹ : (New.LocField v₁)ˣ).val * (c.val - ((resSec v₁ r₀ : New.LocField v₁) + ϖ.val * (resSec v₁ r₁ : New.LocField v₁)) * e.val) = ϖ.val⁻¹ * (y - (resSec v₁ r₁ : New.LocField v₁) * e.val) by simp [y]; field_simp [ϖ.ne_zero]; ring]; exact New.v_uniformizer_inv_mul_le_one_iff.mpr hr₁) f hfK).1
    refine funext fun z ↦ funext fun g ↦ ?_; change U_t f z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ) = U₁ (U₁ f) z g
    rw [show U_t f z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ) = _ from hUt_sum z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ), (hU1 (U₁ f) (hU1 f hfK).2).1 z g, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ ↦ by
      rw [(hU1 f hfK).1 z _]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [mul_assoc, mul_assoc]; congr 2; simp only [QuatAlg.diagAtPlace, ← map_mul]; congr 2; apply Units.ext; refine funext fun i ↦ funext fun j ↦ ?_; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp only [upperUniGL, diagGL_two_val]
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> [rfl; linear_combination ((resSec v₁ r₀ : New.LocField v₁) + ϖ.val * (resSec v₁ r₁ : New.LocField v₁)) * mul_inv_cancel₀ (Units.ne_zero ϖ)]
  have haS_ne := carayol_aS_ne_zero v₁ φ₁ hf_ne ha_S; have hq_ne : ((v₁.q : ℂ) * a_S) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (zero_lt_one.trans v₁.one_lt_q).ne') haS_ne
  have hS_fD'' : quatSphericalS D v₁ φ₁ f_D'' = a_S • f_D'' := funext fun z ↦ funext fun g ↦ by change f_D z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ * D.diagAtPlace v₁ φ₁ 1 ϖ) = a_S • f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ); rw [mul_assoc, (diagAtPlace_diag_comm D v₁ φ₁ ϖ _).eq, ← mul_assoc]; exact congrFun (ha_S z) _
  have hS_inj : Function.Injective (quatSphericalS D v₁ φ₁ (V := IndefWeightSpace F τ₀ w)) := fun x y hxy ↦ funext fun z ↦ funext fun g ↦ by simpa [quatSphericalS, quatRightTranslate, mul_assoc, ϖ] using congrFun (congrArg (fun φ ↦ φ z) hxy) (g * (D.diagAtPlace v₁ φ₁ ϖ ϖ)⁻¹)
  have hU1_inj (c₁ c₂ : ℂ) (h0 : U₁ (c₁ • f_D + c₂ • f_D'') = 0) : c₁ • f_D + c₂ • f_D'' = 0 := by have hpoly : U₁ (U₁ (c₁ • f_D + c₂ • f_D'')) - a_T • U₁ (c₁ • f_D + c₂ • f_D'') + ((v₁.q : ℂ) * a_S) • (c₁ • f_D + c₂ • f_D'') = 0 := (by simp only [map_add, map_smul, hU1_fD, hU1_fD'', map_sub]; module); rw [h0, map_zero, smul_zero, sub_self, zero_add] at hpoly; exact (smul_eq_zero.mp hpoly).resolve_left hq_ne
  have hpow_gen (P : (UpperHalfPlane → D.QuatAdelic → IndefWeightSpace F τ₀ w) →ₗ[ℂ] _) (hP1 : P f_D = f_D) (hP2 : P f_D'' = f_D'') (m : ℕ) : ∃ c₁ c₂ : ℂ, ((U_t ∘ₗ P) ^ m) f_D = c₁ • f_D + c₂ • f_D'' ∧ ((U_t ∘ₗ P) ^ m) f_D ≠ 0 := by
    induction m with | zero => exact ⟨1, 0, by simp, hf_ne⟩ | succ m ih =>
      obtain ⟨c₁, c₂, hm_eq, hm_ne⟩ := ih; let f := c₁ • f_D + c₂ • f_D''; have hPf : P f = f := by simp [f, map_add, map_smul, hP1, hP2]
      have hfK : ∀ u ∈ K', ∀ z g, f z (g * u) = f z g := fun u hu z g ↦ by dsimp [f, f_D'']; rw [hf_K' u hu z g, hf''_K' u hu z g]
      have hS_U1 (d₁ d₂ : ℂ) : quatSphericalS D v₁ φ₁ (d₁ • f_D + d₂ • f_D'') = a_S • (d₁ • f_D + d₂ • f_D'') := by rw [map_add, map_smul, map_smul, show quatSphericalS D v₁ φ₁ f_D = a_S • f_D from funext fun z ↦ ha_S z, hS_fD'']; module
      have hU1_eq : U₁ f = (c₁ * a_T + c₂ * ((v₁.q : ℂ) * a_S)) • f_D + (-c₁) • f_D'' := by simp only [f, map_add, map_smul, hU1_fD, hU1_fD'']; module
      have hU2_eq : U₁ (U₁ f) = ((c₁ * a_T + c₂ * ((v₁.q : ℂ) * a_S)) * a_T - c₁ * ((v₁.q : ℂ) * a_S)) • f_D + (-(c₁ * a_T + c₂ * ((v₁.q : ℂ) * a_S))) • f_D'' := by rw [hU1_eq]; simp only [map_add, map_smul, hU1_fD, hU1_fD'']; module
      have hUt_eq : U_t f = a_S⁻¹ • U₁ (U₁ f) := hS_inj (by rw [hUt_rel f hfK, map_smul, hU2_eq, hS_U1, ← hU2_eq, smul_smul, inv_mul_cancel₀ haS_ne, one_smul])
      refine ⟨a_S⁻¹ * ((c₁ * a_T + c₂ * ((v₁.q : ℂ) * a_S)) * a_T - c₁ * ((v₁.q : ℂ) * a_S)), a_S⁻¹ * -(c₁ * a_T + c₂ * ((v₁.q : ℂ) * a_S)),
        by rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply, hm_eq, hPf, hUt_eq, hU2_eq, smul_add, smul_smul, smul_smul],
        by rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply, hm_eq, hPf, hUt_eq]; exact fun h0 ↦ hm_ne <| hm_eq ▸ hU1_inj c₁ c₂ (by rw [hU1_eq]; exact hU1_inj _ _ (by rw [← hU1_eq]; exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero haS_ne)))⟩
  exact ⟨hU1_fD, hU1_fD'', hUt_rel, fun m ↦ by obtain ⟨_, _, _, hne⟩ := hpow_gen LinearMap.id rfl rfl m; simpa [LinearMap.comp_id] using hne, fun P hP1 hP2 ⟨N, hN⟩ ↦ by obtain ⟨_, _, _, hne⟩ := hpow_gen P hP1 hP2 N; exact hne (by rw [hN, LinearMap.zero_apply])⟩
end OldspaceInvertibility

section TraceNilpotence
theorem isNilpotent_of_sum_nat_mul_trace_pow_eq_zero {ι : Type*} (S : Finset ι) {b₀ : ι} (hb₀ : b₀ ∈ S) {m : ι → ℕ} (hm : ∀ b ∈ S, 0 < m b)
    (X : ι → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)] [∀ b, Module.Finite ℂ (X b)] (A : ∀ b, Module.End ℂ (X b)) (htr : ∀ k : ℕ, 0 < k → ∑ b ∈ S, (m b : ℂ) * LinearMap.trace ℂ (X b) ((A b) ^ k) = 0) : IsNilpotent (A b₀) := by
  let Total := ∀ b : S, Fin (m b.1) → X b.1
  let T : Module.End ℂ Total := { toFun := fun x b i ↦ A b.1 (x b i), map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hT_pow (k : ℕ) (x : Total) (b : S) (i : Fin (m b.1)) : (T ^ k) x b i = ((A b.1) ^ k) (x b i) := by induction k generalizing x with | zero => rfl | succ k ih => simp [pow_succ', ih, T]
  let inj (b : S) (i : Fin (m b.1)) : X b.1 →ₗ[ℂ] Total :=
    { toFun := fun v b' i' ↦ if h : b = b' then if i' = h ▸ i then h ▸ v else 0 else 0
      map_add' := fun u v ↦ funext fun b' ↦ funext fun i' ↦ by
        change _ = (if h : b = b' then if i' = h ▸ i then h ▸ u else 0 else 0) + (if h : b = b' then if i' = h ▸ i then h ▸ v else 0 else 0); by_cases h : b = b'
        · subst h; split_ifs <;> simp
        · simp [h]
      map_smul' := fun c v ↦ funext fun b' ↦ funext fun i' ↦ by
        change _ = c • (if h : b = b' then if i' = h ▸ i then h ▸ v else 0 else 0); by_cases h : b = b'
        · subst h; split_ifs <;> simp
        · simp [h] }
  let proj (b : S) (i : Fin (m b.1)) : Total →ₗ[ℂ] X b.1 := { toFun := fun x ↦ x b i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hT_nil : IsNilpotent T := LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.2 fun k hk ↦ by
    have hdecomp : T ^ k = ∑ b : S, ∑ i : Fin (m b.1), inj b i ∘ₗ ((A b.1) ^ k) ∘ₗ proj b i := by
      refine LinearMap.ext fun x ↦ funext fun b' ↦ funext fun i' ↦ ?_; simp only [LinearMap.sum_apply, LinearMap.comp_apply, hT_pow, proj]
      change _ = (∑ b : S, ∑ i : Fin (m b.1), inj b i ((A b.1 ^ k) (x b i))) b' i'; dsimp only [Total]; rw [Finset.sum_apply, Finset.sum_apply]; simp_rw [Finset.sum_apply]
      rw [Finset.sum_eq_single b' (fun b _ hb ↦ Finset.sum_eq_zero fun i _ ↦ by simp [inj, hb]) (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single i' (fun i _ hi ↦ by simp [inj, hi.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [inj]
    have hterm (b : S) (i : Fin (m b.1)) : LinearMap.trace ℂ Total (inj b i ∘ₗ ((A b.1) ^ k) ∘ₗ proj b i) = LinearMap.trace ℂ (X b.1) ((A b.1) ^ k) := by rw [LinearMap.trace_comp_comm' (((A b.1) ^ k) ∘ₗ proj b i) (inj b i), LinearMap.comp_assoc, show proj b i ∘ₗ inj b i = LinearMap.id by ext v; simp [proj, inj], LinearMap.comp_id]
    rw [hdecomp, map_sum]; simp_rw [map_sum, hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; simpa [Finset.sum_attach S (fun b ↦ (m b : ℂ) * LinearMap.trace ℂ (X b) ((A b) ^ k))] using htr k hk
  obtain ⟨N, hN⟩ := hT_nil; refine ⟨N, ?_⟩; ext v; have h1 := congrFun (congrFun (congrArg (fun f : Module.End ℂ Total ↦ f (inj ⟨b₀, hb₀⟩ ⟨0, hm b₀ hb₀⟩ v)) hN) ⟨b₀, hb₀⟩) ⟨0, hm b₀ hb₀⟩
  rw [hT_pow] at h1; simp only [inj, LinearMap.coe_mk, AddHom.coe_mk] at h1; change (A b₀ ^ N) v = 0 at h1; exact h1

theorem carayol_cauchy_nilpotent_contradiction {F : Type} [Field F] [NumberField F] {w : QuatWeight F} {τ₀ : InfinitePlace F} (hw : ∀ τ, 2 ≤ w.k τ)
    (X : ({τ : InfinitePlace F // τ ≠ τ₀} → ℕ) → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)] [∀ b, Module.Finite ℂ (X b)] (A : ∀ b, Module.End ℂ (X b)) (h_not_nil : ¬ IsNilpotent (A 0))
    (htr : ∀ m : ℕ, 1 ≤ m → ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ Finset.range ((w.k τ.1 - 2) / 2 + 1)), ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b * LinearMap.trace ℂ (X b) ((A b) ^ m) = 0) : False := by
  let S := Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ Finset.range ((w.k τ.1 - 2) / 2 + 1)); let m_nat (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) : ℕ := (w.k τ₀ - 1) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (w.k τ.1 - 1 - 2 * b τ)
  refine h_not_nil (isNilpotent_of_sum_nat_mul_trace_pow_eq_zero S (m := m_nat) (Fintype.mem_piFinset.mpr fun τ ↦ Finset.mem_range.mpr (Nat.zero_lt_succ _))
    (fun b hb ↦ Nat.mul_pos (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (hw τ₀))) (Finset.prod_pos fun τ _ ↦ by have h2b : 2 * b τ ≤ w.k τ.1 - 2 := le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hb) τ)))) (Nat.mul_div_le (w.k τ.1 - 2) 2); exact Nat.sub_pos_of_lt (by have := hw τ.1; omega))) X A fun k hk ↦ ?_)
  convert htr k hk using 2 with b _; simp [m_nat, carayolCauchyMult, mul_assoc]
end TraceNilpotence
end Lib.HilbertGalois.Carayol
