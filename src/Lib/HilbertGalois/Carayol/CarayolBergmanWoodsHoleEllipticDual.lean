module
public import Lib.HilbertGalois.Carayol.CarayolIwahoriNilpotent
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
/-! # Dual-Weight Construction and Lower-Triangular `U_t⁻` Non-Nilpotence -/
@[expose] public section
noncomputable section
open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Quaternion NumberField Matrix UpperHalfPlane ComplexConjugate
namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F]
/-- Dual weight `w*` of parallel weight `4 - k`, reduced norm `dualNrdUnit`, and `K_dual := K ⊓ ker (ω_D ∘ nrd)`. -/
def carayolDualWeight (w : QuatWeight F) (k : ℤ) : QuatWeight F where k := w.k; detPow τ := w.detPow τ + 2 - k
def dualNrdHom0 (D : QuatAlg F) : D.AdelicRing →*₀ New.𝔸f F where
  toFun x := quatNrd x; map_zero' := (by simp [quatNrd]); map_one' := (by simp [quatNrd])
  map_mul' x y := (by rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩; simp [quatNrd]; ring)
def dualNrdUnit (D : QuatAlg F) : D.QuatAdelic →* (New.𝔸f F)ˣ := Units.map (dualNrdHom0 D).toMonoidHom
lemma continuous_dualNrdUnit (D : QuatAlg F) : Continuous (dualNrdUnit D) := Units.continuous_map <|
  show Continuous fun x : D.AdelicRing ↦ dualNrdHom0 D x from by
    have hc : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b) : D.AdelicRing → Fin 4 → New.𝔸f F) := continuous_induced_dom
    have hfn : (fun x : D.AdelicRing ↦ dualNrdHom0 D x) = fun x ↦ x.re * x.re - (algebraMap F (New.𝔸f F) D.a) * (x.imI * x.imI) - (algebraMap F (New.𝔸f F) D.b) * (x.imJ * x.imJ) + (algebraMap F (New.𝔸f F) D.a) * (algebraMap F (New.𝔸f F) D.b) * (x.imK * x.imK) := by ext1 ⟨_,_,_,_⟩; simp [dualNrdHom0, quatNrd]; ring
    rw [hfn]; exact (((((continuous_apply 0).comp hc).mul ((continuous_apply 0).comp hc)).sub (continuous_const.mul (((continuous_apply 1).comp hc).mul ((continuous_apply 1).comp hc)))).sub (continuous_const.mul (((continuous_apply 2).comp hc).mul ((continuous_apply 2).comp hc)))).add (continuous_const.mul (((continuous_apply 3).comp hc).mul ((continuous_apply 3).comp hc)))
def carayolDualLevel (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (ω_D : (New.𝔸f F)ˣ →* ℂˣ) : Subgroup D.QuatAdelic := K ⊓ (ω_D.comp (dualNrdUnit D)).ker
lemma isOpen_carayolDualLevel {D : QuatAlg F} {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic)) {ω_D : (New.𝔸f F)ˣ →* ℂˣ} (hωo : IsOpen (ω_D.ker : Set (New.𝔸f F)ˣ)) : IsOpen (carayolDualLevel D K ω_D : Set D.QuatAdelic) := hKo.inter (hωo.preimage (continuous_dualNrdUnit D))
lemma carayolDualLevel_le {D : QuatAlg F} (K : Subgroup D.QuatAdelic) (ω_D : (New.𝔸f F)ˣ →* ℂˣ) : carayolDualLevel D K ω_D ≤ K := inf_le_left
private lemma evalAt_singleQuat_self {D : QuatAlg F} (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)
private lemma evalAt_singleQuat_ne {D : QuatAlg F} {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])
private lemma quatAdelic_ext_dual {D : QuatAlg F} {x y : D.QuatAdelic} (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))
private lemma evalAt_locIdele_eq (v w : New.FinPlace F) (u : (New.LocField v)ˣ) : (New.locIdele v u).val.val w = open scoped Classical in if h : w = v then h ▸ u.val else 1 := by
  open scoped Classical in change New.evalAt w (1 + New.singleAdele v (u.val - 1)) = _
  by_cases hw : w = v <;> [(subst hw; rw [dite_eq_left_of_eq_true (eq_true rfl)]; simp); (rw [dite_eq_right_of_eq_false (eq_false hw)]; simp [hw])]
omit [NumberField F] in
private lemma quatNrd_quatMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b : R} (x : QuaternionAlgebra R a 0 b) : quatNrd (quatMap f x) = f (quatNrd x) := by
  rcases x with ⟨r, i, j, k⟩; dsimp only [quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  change ((⟨f r, f i, f j, f k⟩ : QuaternionAlgebra S (f a) 0 (f b)) * star ⟨f r, f i, f j, f k⟩).re = f ((⟨r, i, j, k⟩ : QuaternionAlgebra R a 0 b) * star ⟨r, i, j, k⟩).re; simp [map_add, map_mul]
omit [NumberField F] in
lemma quatNrd_algEquiv_mat_gen {R : Type*} [Field R] {a b : R} (φ : QuaternionAlgebra R a 0 b ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) (x : QuaternionAlgebra R a 0 b) : quatNrd x = (φ x).det := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by rcases x with ⟨_,_,_,_⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (simp [quatTrd, quatNrd, pow_two]; ring)
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this; rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) - (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) + ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin; exact (sub_eq_zero.mp (congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hlin |>.trans (by simp)).symm).symm
  · set r : R := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hxr : x = r • (1 : QuaternionAlgebra R a 0 b) := φ.injective <| by simpa [map_smul, map_one, smul_smul, h, r, div_eq_inv_mul] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
    rw [hxr, show r • (1 : QuaternionAlgebra R a 0 b) = ⟨r, 0, 0, 0⟩ from QuaternionAlgebra.ext (by simp [Algebra.smul_def]) (by simp) (by simp) (by simp),
      show φ ⟨r, 0, 0, 0⟩ = r • (1 : Matrix (Fin 2) (Fin 2) R) from by rw [← show r • (1 : QuaternionAlgebra R a 0 b) = ⟨r, 0, 0, 0⟩ from QuaternionAlgebra.ext (by simp [Algebra.smul_def]) (by simp) (by simp) (by simp), map_smul, map_one], Matrix.smul_one_eq_diagonal, Matrix.det_diagonal]; simp [quatNrd, pow_two]
private lemma localIntGL_det_v {v : New.FinPlace F} (M : GL (Fin 2) (New.LocField v)) (hM : M ∈ New.localIntGL (Fin 2) v) : Valued.v M.val.det = 1 := by
  have hm := New.mem_intGL.mp hM
  have hle (N : Matrix (Fin 2) (Fin 2) (New.LocField v)) (hN : ∀ i j, N i j ∈ New.LocInt v) : Valued.v N.det ≤ 1 := by
    rw [Matrix.det_fin_two]; exact Valued.v.map_sub_le (by rw [map_mul]; exact mul_le_one' (New.mem_LocInt.mp (hN 0 0)) (New.mem_LocInt.mp (hN 1 1))) (by rw [map_mul]; exact mul_le_one' (New.mem_LocInt.mp (hN 0 1)) (New.mem_LocInt.mp (hN 1 0)))
  have hdet_inv : M⁻¹.val.det = M.val.det⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
  have d2 := hle M⁻¹.val hm.2; rw [hdet_inv, map_inv₀] at d2
  exact le_antisymm (hle M.val hm.1) ((inv_le_one_iff₀.mp d2).resolve_left (not_le_of_gt (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr (Matrix.isUnit_det_of_left_inverse M.inv_mul).ne_zero))))
lemma dualNrdUnit_singleQuatUnit {D : QuatAlg F} (v : New.FinPlace F) (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (M : GL (Fin 2) (New.LocField v)) :
    dualNrdUnit D (D.singleQuatUnit v (Units.map φ.symm.toMonoidHom M)) = New.locIdele v (Matrix.GeneralLinearGroup.det M) := Units.ext <| Subtype.ext <| funext fun w ↦ by
  open scoped Classical in change quatNrd (D.evalAt w (D.singleQuatUnit v (Units.map φ.symm.toMonoidHom M))).val = _
  rw [evalAt_locIdele_eq]; by_cases hw : w = v <;> [(subst hw; rw [dite_eq_left_of_eq_true (eq_true rfl), evalAt_singleQuat_self, quatNrd_algEquiv_mat_gen φ]; simp [Units.coe_map, φ.apply_symm_apply]); (rw [dite_eq_right_of_eq_false (eq_false hw), evalAt_singleQuat_ne hw]; simp [quatNrd])]
private lemma diagAtPlace_same_eq_scalar {D : QuatAlg F} (v : New.FinPlace F) (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (u : (New.LocField v)ˣ) :
    D.diagAtPlace v φ u u = carayolQuatScalarUnit D (New.locIdele v u) := quatAdelic_ext_dual fun w' ↦ by
  open scoped Classical in have hl : (D.evalAt w' (carayolQuatScalarUnit D (New.locIdele v u))).val = ⟨(New.locIdele v u).val.val w', 0, 0, 0⟩ := rfl
  by_cases hw : w' = v
  · subst hw; change D.evalAt w' (D.singleQuatUnit w' _) = _; rw [evalAt_singleQuat_self]; apply Units.ext; rw [hl, evalAt_locIdele_eq, dite_eq_left_of_eq_true (eq_true rfl)]
    change φ.symm (TauCeti.diagGL ![u, u]).val = ⟨u.val, 0, 0, 0⟩
    rw [show (TauCeti.diagGL ![u, u]).val = algebraMap (New.LocField w') _ u.val from by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal], φ.symm.commutes]; rfl
  · change D.evalAt w' (D.singleQuatUnit v _) = _; rw [evalAt_singleQuat_ne hw]; apply Units.ext; rw [hl, evalAt_locIdele_eq, dite_eq_right_of_eq_false (eq_false hw)]; rfl

lemma omega_locIdele_eq_one_of_isMaximalCompactAt {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    (v : New.FinPlace F) (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (hmax : IsMaximalCompactAt D K v φ)
    {f_D : IndefQuatFn D τ₀ w} (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) (u : (New.LocField v)ˣ) (hu : Valued.v u.val = 1) : ω_D (New.locIdele v u) = 1 := by
  let u0 : (New.LocInt v)ˣ := ⟨⟨u.val, New.mem_LocInt.mpr hu.le⟩, ⟨u⁻¹.val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  let M0 : GL (Fin 2) (New.LocInt v) := ⟨!![u0.1, 0; 0, u0.1], !![u0⁻¹.1, 0; 0, u0⁻¹.1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hM0_eq : Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M0 = TauCeti.diagGL ![u, u] := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [M0, u0]
  have huK : carayolQuatScalarUnit D (New.locIdele v u) ∈ K := by rw [← diagAtPlace_same_eq_scalar v φ u, QuatAlg.diagAtPlace, ← hM0_eq]; exact hmax.1 M0
  obtain ⟨z, g, hzg⟩ : ∃ z g, f_D z g ≠ 0 := by by_contra h; push Not at h; exact hf_ne (by ext z g i; exact congrFun (h z g) i)
  have h1 := hω (New.locIdele v u) z g; rw [hfK _ huK] at h1
  exact Units.ext <| sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, Units.val_one, one_smul, ← h1, sub_self])).resolve_right hzg)

lemma isMaximalCompactAt_carayolDualLevel {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    (v : New.FinPlace F) (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (hmax : IsMaximalCompactAt D K v φ)
    {f_D : IndefQuatFn D τ₀ w} (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) : IsMaximalCompactAt D (carayolDualLevel D K ω_D) v φ := by
  refine ⟨fun M0 ↦ ⟨hmax.1 M0, ?_⟩, fun k hk ↦ hmax.2 k hk.1⟩
  change ω_D (dualNrdUnit D (D.singleQuatUnit v (Units.map φ.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M0)))) = 1
  rw [dualNrdUnit_singleQuatUnit]; exact omega_locIdele_eq_one_of_isMaximalCompactAt v φ hmax hfK hf_ne hω _ (localIntGL_det_v _ ⟨M0, rfl⟩)

/-- Dual form `g_D = (ω_D ∘ nrd)⁻¹ • f_D` of dual weight `carayolDualWeight w k`. -/
def carayolDualForm (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F) (k : ℤ) (ω_D : (New.𝔸f F)ˣ →* ℂˣ) (f_D : IndefQuatFn D τ₀ w) :
    IndefQuatFn D τ₀ (carayolDualWeight w k) := fun z g ↦ ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ • f_D z g
lemma carayolDualForm_ne_zero {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} {k : ℤ} {ω_D : (New.𝔸f F)ˣ →* ℂˣ} {f_D : IndefQuatFn D τ₀ w}
    (hf_ne : f_D ≠ 0) : carayolDualForm D τ₀ w k ω_D f_D ≠ 0 := fun h0 ↦ hf_ne <| funext fun z ↦ funext fun g ↦ (smul_eq_zero.mp (congrFun (congrFun h0 z) g)).resolve_left (inv_ne_zero (Units.ne_zero _))

private lemma omega_principalIdele_eq [NumberField.IsTotallyReal F] {D : QuatAlg F} {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀} {k : ℕ}
    {w : QuatWeight F} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (hw_wt : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {K : Subgroup D.QuatAdelic} {f_D : IndefQuatFn D τ₀ w} (hf_mem : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) (a : Fˣ) : (ω_D (New.principalIdele a) : ℂ) = ∏ τ : InfinitePlace F, (τ.embedding a.val) ^ ((k : ℤ) - 2) := by
  obtain ⟨z, g, hzg⟩ : ∃ z g, f_D z g ≠ 0 := by by_contra h; push Not at h; exact hf_ne (by ext z g i; exact congrFun (h z g) i)
  have hcomm : g * carayolQuatScalarUnit D (New.principalIdele a) = D.diagEmb (centralUnit D a) * g := by
    rw [show carayolQuatScalarUnit D (New.principalIdele a) = D.diagEmb (centralUnit D a) from Units.ext <| QuaternionAlgebra.ext rfl rfl rfl rfl]; exact (inv_mul_eq_iff_eq_mul.mp (by rw [← mul_assoc]; exact centralUnit_comm D a g)).symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hω, hcomm, indefQuatForms_central_principal hw_ge hw_wt hf_mem, sub_self])).resolve_right hzg)

lemma carayolDualForm_mem [NumberField.IsTotallyReal F] {D : QuatAlg F} {τ₀ : InfinitePlace F} (hF : 2 ≤ Module.finrank ℚ F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) {hsplit : D.IsSplitAtInfPlace τ₀} {k : ℕ} {w : QuatWeight F} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (hw_wt : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {K : Subgroup D.QuatAdelic} {f_D : IndefQuatFn D τ₀ w} (hf_mem : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) : carayolDualForm D τ₀ w k ω_D f_D ∈ IndefQuatForms D τ₀ hsplit (carayolDualWeight w k) (carayolDualLevel D K ω_D) := by
  refine ⟨fun γ hγ g z ↦ ?_, fun u hu z g ↦ ?_, fun g i ↦ (hf_mem.2.2 g i).const_mul _⟩
  · let aγ : Fˣ := Units.mk0 (D.nrd γ.val) (nrd_ne_zero_of_indefinite hF hindef γ.ne_zero)
    have h_nrd_diag : dualNrdUnit D (D.diagEmb γ) = New.principalIdele aγ := Units.ext <| Subtype.ext <| funext fun v ↦ by
      change quatNrd (quatMap (New.evalAt v) (quatMap (algebraMap F (New.𝔸f F)) γ.val)) = New.evalAt v (algebraMap F (New.𝔸f F) aγ.val); rw [quatNrd_quatMap (New.evalAt v), quatNrd_quatMap (algebraMap F (New.𝔸f F))]; rfl
    have h_om : ((ω_D (dualNrdUnit D (D.diagEmb γ * g)) : ℂˣ) : ℂ)⁻¹ = (∏ τ : InfinitePlace F, (τ.embedding aγ.val) ^ (2 - (k : ℤ))) * ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ := by
      rw [map_mul, map_mul, Units.val_mul, mul_inv, h_nrd_diag, omega_principalIdele_eq hw_ge hw_wt hf_mem hf_ne hω]; congr 1; rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun τ _ ↦ by rw [← zpow_neg, neg_sub]
    have hτ₀_emb (τ : InfinitePlace F) : (realEmb τ (D.nrd γ.val) : ℂ) = τ.embedding aγ.val := by rw [realEmb, InfinitePlace.embedding_of_isReal_apply]; rfl
    have h_det_τ (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : (D.toGL2Complex τ.1 γ).det.val = τ.1.embedding aγ.val :=
      (quatNrd_algEquiv_mat_gen (quatComplexSplit (τ.1.embedding D.a) (τ.1.embedding D.b) ((map_ne_zero_iff _ τ.1.embedding.injective).mpr D.ha) ((map_ne_zero_iff _ τ.1.embedding.injective).mpr D.hb)) (quatMap τ.1.embedding γ.val)).symm.trans (quatNrd_quatMap τ.1.embedding γ.val)
    have hprod_split : (∏ τ : InfinitePlace F, (τ.embedding aγ.val) ^ (2 - (k : ℤ))) = (τ₀.embedding aγ.val) ^ (2 - (k : ℤ)) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (τ.1.embedding aγ.val) ^ (2 - (k : ℤ)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun τ : InfinitePlace F ↦ (τ.embedding aγ.val) ^ (2 - (k : ℤ))) (Finset.mem_univ τ₀), Finset.prod_subtype (Finset.univ.erase τ₀) (p := (· ≠ τ₀)) (fun τ ↦ by simp)]
    have hsl : indefSlash D τ₀ hsplit (carayolDualWeight w k) γ (fun u ↦ carayolDualForm D τ₀ w k ω_D f_D u (D.diagEmb γ * g)) z =
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (τ.1.embedding aγ.val) ^ (2 - (k : ℤ))) • ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ • (indefSlash D τ₀ hsplit w γ (fun u ↦ f_D u (D.diagEmb γ * g)) z : IndefWeightSpace F τ₀ (carayolDualWeight w k)) := by
      dsimp only [indefSlash, carayolDualForm, carayolDualWeight]; rw [h_om, hprod_split, smul_smul, smul_smul, smul_smul]
      have hτ₀_ne : τ₀.embedding aγ.val ≠ 0 := (map_ne_zero_iff _ τ₀.embedding.injective).mpr aγ.ne_zero
      congr 1; rw [hτ₀_emb τ₀, show (1 - (w.detPow τ₀ + 2 - (k : ℤ))) = (1 - w.detPow τ₀) - (2 - (k : ℤ)) by ring, zpow_sub₀ hτ₀_ne]; field_simp [hτ₀_ne]
    have hrep : D.indefWeightRep τ₀ (carayolDualWeight w k) γ (carayolDualForm D τ₀ w k ω_D f_D z g) =
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (τ.1.embedding aγ.val) ^ (2 - (k : ℤ))) • ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ • (D.indefWeightRep τ₀ w γ (f_D z g) : IndefWeightSpace F τ₀ (carayolDualWeight w k)) := by
      let f0 : IndefWeightSpace F τ₀ (carayolDualWeight w k) := f_D z g
      rw [← show ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ • f0 = carayolDualForm D τ₀ w k ω_D f_D z g from rfl, map_smul, smul_comm]; congr 1; refine funext fun idx ↦ ?_
      change (∑ idx', ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ).det.val ^ (w.detPow τ.1 + 2 - (k : ℤ))) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)) * f0 idx') = (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, τ.1.embedding aγ.val ^ (2 - (k : ℤ))) * ∑ idx', (((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ).det.val ^ w.detPow τ.1) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)) * f0 idx')
      have hp : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ).det.val ^ (w.detPow τ.1 + 2 - (k : ℤ))) = (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, τ.1.embedding aγ.val ^ (2 - (k : ℤ))) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ).det.val ^ w.detPow τ.1 := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun τ _ ↦ ?_; rw [show w.detPow τ.1 + 2 - (k : ℤ) = w.detPow τ.1 + (2 - (k : ℤ)) by ring, h_det_τ τ, zpow_add₀ (h_det_τ τ ▸ Units.ne_zero _), mul_comm]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx' _ ↦ ?_; rw [hp]; ring
    rw [hsl, hrep, show (indefSlash D τ₀ hsplit w γ (fun u ↦ f_D u (D.diagEmb γ * g)) z : IndefWeightSpace F τ₀ (carayolDualWeight w k)) = D.indefWeightRep τ₀ w γ (f_D z g) from hf_mem.1 γ hγ g z]
  · change (((ω_D (dualNrdUnit D (g * u)) : ℂˣ) : ℂ)⁻¹ • (f_D z (g * u) : IndefWeightSpace F τ₀ w)) = _; rw [map_mul, map_mul, Units.val_mul, mul_inv, show ω_D (dualNrdUnit D u) = 1 from hu.2, Units.val_one, inv_one, mul_one, hf_mem.2.1 u hu.1 z g]; rfl

lemma carayolDualForm_heckeS {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} {k : ℤ} (v : New.FinPlace F) (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) {f_D : IndefQuatFn D τ₀ w} (hf_ne : f_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) {a_S : ℂ} (ha_S : ∀ z : UpperHalfPlane, quatRightTranslate (D.diagAtPlace v φ (New.uniformizer v) (New.uniformizer v)) (f_D z) = a_S • f_D z) :
    (ω_D (New.locIdele v (New.uniformizer v)) : ℂ) = a_S ∧ ∀ z : UpperHalfPlane, quatRightTranslate (D.diagAtPlace v φ (New.uniformizer v) (New.uniformizer v)) ((carayolDualForm D τ₀ w k ω_D f_D) z) = a_S⁻¹ • (carayolDualForm D τ₀ w k ω_D f_D) z := by
  have heq_sc := diagAtPlace_same_eq_scalar v φ (New.uniformizer v); obtain ⟨z0, g0, hz0⟩ : ∃ z g, f_D z g ≠ 0 := by by_contra h; push Not at h; exact hf_ne (by ext z g i; exact congrFun (h z g) i)
  have ha_eq : (ω_D (New.locIdele v (New.uniformizer v)) : ℂ) = a_S := by have h1 := congrFun (ha_S z0) g0; change f_D z0 (g0 * D.diagAtPlace v φ (New.uniformizer v) (New.uniformizer v)) = a_S • f_D z0 g0 at h1; rw [heq_sc, hω] at h1; exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hz0)
  have hsc : dualNrdUnit D (carayolQuatScalarUnit D (New.locIdele v (New.uniformizer v))) = (New.locIdele v (New.uniformizer v)) ^ 2 := Units.ext <| Subtype.ext <| funext fun w' ↦ by let r := (New.locIdele v (New.uniformizer v)).val.val w'; change ((⟨r, 0, 0, 0⟩ : D.atFinPlace w') * star ⟨r, 0, 0, 0⟩).re = r ^ 2; simp [sq]
  refine ⟨ha_eq, fun z ↦ funext fun g ↦ ?_⟩; change (((ω_D (dualNrdUnit D (g * D.diagAtPlace v φ (New.uniformizer v) (New.uniformizer v))) : ℂˣ) : ℂ)⁻¹ • f_D z _ : IndefWeightSpace F τ₀ w) = (a_S⁻¹ • ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ • f_D z g : IndefWeightSpace F τ₀ w)
  rw [heq_sc, map_mul, hsc, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mul_inv, hω, ha_eq, smul_smul, smul_smul]; have ha0 : a_S ≠ 0 := ha_eq ▸ Units.ne_zero _; exact congrArg (· • f_D z g) (by field_simp [ha0])

lemma carayolDualForm_heckeT {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} {k : ℤ} {K : Subgroup D.QuatAdelic} (v : New.FinPlace F) (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (hmax : IsMaximalCompactAt D K v φ)
    {f_D : IndefQuatFn D τ₀ w} (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0) {ω_D : (New.𝔸f F)ˣ →* ℂˣ} (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g) {a_T a_S : ℂ} (ha_T : indefQuatHeckeT D v φ K f_D = a_T • f_D)
    (ha_S : ∀ z : UpperHalfPlane, quatRightTranslate (D.diagAtPlace v φ (New.uniformizer v) (New.uniformizer v)) (f_D z) = a_S • f_D z) : indefQuatHeckeT D v φ (carayolDualLevel D K ω_D) (carayolDualForm D τ₀ w k ω_D f_D) = (a_S⁻¹ * a_T) • carayolDualForm D τ₀ w k ω_D f_D := by
  have hmax_dual := isMaximalCompactAt_carayolDualLevel v φ hmax hfK hf_ne hω; have ha_eq := (carayolDualForm_heckeS v φ hf_ne hω ha_S (k := k)).1
  have hgK : ∀ u ∈ carayolDualLevel D K ω_D, ∀ z g, carayolDualForm D τ₀ w k ω_D f_D z (g * u) = carayolDualForm D τ₀ w k ω_D f_D z g := fun u hu z g ↦ by
    change (((ω_D (dualNrdUnit D (g * u)) : ℂˣ) : ℂ)⁻¹ • f_D z (g * u) : IndefWeightSpace F τ₀ w) = _; rw [map_mul, map_mul, Units.val_mul, mul_inv, show ω_D (dualNrdUnit D u) = 1 from hu.2, Units.val_one, inv_one, mul_one, hfK u hu.1]; rfl
  refine funext fun z ↦ funext fun g ↦ ?_; rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ hmax_dual _ hgK z g]
  have hcos (L : CarayolDim1Subspace v) : (ω_D (dualNrdUnit D (carayolCosetElem D v φ L.1)) : ℂ) = a_S := by
    obtain ⟨h_off, h_double, _⟩ := carayolCosetElem_local_props D v φ L.1; let u0 : (New.LocField v)ˣ := (Matrix.GeneralLinearGroup.det (Units.map φ.toMonoidHom (D.evalAt v (carayolCosetElem D v φ L.1)))) * (New.uniformizer v)⁻¹
    have hu0 : Valued.v u0.val = 1 := by
      have hdet := h_double.2.2; rw [L.2, Nat.cast_one, New.val_transposeGL, Matrix.det_transpose] at hdet
      change Valued.v ((Units.map φ.toMonoidHom (D.evalAt v (carayolCosetElem D v φ L.1))).val.det * (New.uniformizer v).val⁻¹) = 1; rw [map_mul, hdet, map_inv₀, New.v_uniformizer v, ← WithZero.exp_neg, ← WithZero.exp_add]; simp
    have hnrd : dualNrdUnit D (carayolCosetElem D v φ L.1) = New.locIdele v (New.uniformizer v) * New.locIdele v u0 := by
      open scoped Classical in apply Units.ext; refine Subtype.ext <| funext fun w' ↦ ?_; change quatNrd (D.evalAt w' (carayolCosetElem D v φ L.1)).val = (New.locIdele v (New.uniformizer v)).val.val w' * (New.locIdele v u0).val.val w'
      rw [evalAt_locIdele_eq, evalAt_locIdele_eq]; by_cases hw : w' = v
      · subst hw; simp only [↓reduceDIte, quatNrd_algEquiv_mat_gen φ]; change (Units.map φ.toMonoidHom (D.evalAt w' (carayolCosetElem D w' φ L.1))).val.det = _; simp [u0, mul_comm]
      · simp only [hw, ↓reduceDIte, h_off w' hw]; simp [quatNrd]
    rw [hnrd, map_mul, Units.val_mul, omega_locIdele_eq_one_of_isMaximalCompactAt v φ hmax hfK hf_ne hω u0 hu0, Units.val_one, mul_one, ha_eq]
  have hsum : (∑ L : CarayolDim1Subspace v, (carayolDualForm D τ₀ w k ω_D f_D z (g * carayolCosetElem D v φ L.1) : IndefWeightSpace F τ₀ w)) = (a_S⁻¹ * ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹) • ∑ L : CarayolDim1Subspace v, f_D z (g * carayolCosetElem D v φ L.1) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun L _ ↦ ?_; change ((ω_D (dualNrdUnit D (g * carayolCosetElem D v φ L.1)) : ℂˣ) : ℂ)⁻¹ • f_D z _ = _; rw [map_mul (dualNrdUnit D), map_mul ω_D, Units.val_mul, mul_inv, hcos L, mul_comm ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ a_S⁻¹]
  change (∑ L : CarayolDim1Subspace v, (carayolDualForm D τ₀ w k ω_D f_D z (g * carayolCosetElem D v φ L.1) : IndefWeightSpace F τ₀ w)) = ((a_S⁻¹ * a_T) • ((ω_D (dualNrdUnit D g) : ℂˣ) : ℂ)⁻¹ • f_D z g : IndefWeightSpace F τ₀ w)
  rw [hsum, ← indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ hmax f_D hfK z g, ha_T, Pi.smul_apply, Pi.smul_apply, smul_smul, smul_smul]; exact congrArg (· • f_D z g) (by ring)
/-- Lower-triangular unipotent matrix `!![1, 0; b, 1]` and transposed operator `U_t⁻ := diag(ϖ⁻¹, ϖ)`. -/
def lowerUniGL {R : Type*} [CommRing R] (b : R) : GL (Fin 2) R := ⟨!![1, 0; b, 1], !![1, 0; -b, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
lemma lowerUniGL_mem_proIwahori {v : New.FinPlace F} {b : New.LocField v} (hb : Valued.v b < 1) : lowerUniGL b ∈ New.proIwahori :=
  New.mem_proIwahori.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lowerUniGL]; exact hb.le, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [lowerUniGL] at hij ⊢; exact hb, fun i ↦ by fin_cases i <;> simp [lowerUniGL]⟩
def indefQuatHeckeUtInv (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (K' : Subgroup D.QuatAdelic) {V : Type*} [AddCommGroup V] [Module ℂ V] : (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) := indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁)⁻¹ (New.uniformizer v₁)) K'
private def resSec' (v : New.FinPlace F) : New.ResField v → New.LocInt v := Function.surjInv IsLocalRing.residue_surjective
private lemma residue_resSec' (v : New.FinPlace F) (r : New.ResField v) : IsLocalRing.residue (New.LocInt v) (resSec' v r) = r := Function.surjInv_eq IsLocalRing.residue_surjective r
private lemma resSec_eq_of_val_sub_lt_one' {v : New.FinPlace F} {r₁ r₂ : New.ResField v} (h : Valued.v ((resSec' v r₂ : New.LocField v) - resSec' v r₁) < 1) : r₁ = r₂ := by
  have h0 : IsLocalRing.residue (New.LocInt v) (resSec' v r₂ - resSec' v r₁) = 0 := New.residue_eq_zero_iff_valuation_lt_one.mpr (by simpa using h); rw [map_sub, residue_resSec', residue_resSec', sub_eq_zero] at h0; exact h0.symm
private lemma resSec_sub_mul_lt_one' {v : New.FinPlace F} (c e : New.LocInt v) (he : Valued.v e.val = 1) : ∃ r : New.ResField v, Valued.v (c.val - (resSec' v r : New.LocField v) * e.val) < 1 := by
  have he0 : e.val ≠ 0 := (fun h ↦ by simp [h] at he)
  have hce : Valued.v (c.val * e.val⁻¹) ≤ 1 := by rw [map_mul, map_inv₀, he, inv_one, mul_one]; exact New.mem_LocInt.mp c.prop
  let r := IsLocalRing.residue (New.LocInt v) ⟨c.val * e.val⁻¹, hce⟩; have hlt := New.residue_eq_zero_iff_valuation_lt_one.mp (by simp [r, RingHom.map_sub, residue_resSec'] : IsLocalRing.residue (New.LocInt v) (⟨c.val * e.val⁻¹, hce⟩ - resSec' v r) = 0)
  exact ⟨r, by rw [show c.val - (resSec' v r : New.LocField v) * e.val = (c.val * e.val⁻¹ - resSec' v r) * e.val by field_simp [he0], map_mul, he, mul_one]; exact hlt⟩
private lemma v_uniformizer_lt_one' (v : New.FinPlace F) : Valued.v (New.uniformizer v).val < 1 := by rw [New.v_uniformizer, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
private lemma val_unit_of_sub_lt_one' {v : New.FinPlace F} {e : New.LocField v} (he : Valued.v (e - 1) < 1) : Valued.v e = 1 :=
  le_antisymm (by rw [show e = 1 + (e - 1) by ring]; exact Valued.v.map_add_le (by rw [map_one]) he.le) <| not_lt.mp fun hlt ↦ by have h1 : Valued.v (1 : New.LocField v) < 1 := (by rw [show (1 : New.LocField v) = e - (e - 1) by ring]; exact Valued.v.map_sub_lt hlt he); rw [map_one] at h1; exact lt_irrefl _ h1
private lemma diagGL_two_val' {R : Type*} [CommRing R] (a b : Rˣ) : (TauCeti.diagGL ![a, b] : Matrix (Fin 2) (Fin 2) R) = !![a.1, 0; 0, b.1] := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma diagGL_two_inv' {R : Type*} [CommRing R] (a b : Rˣ) : (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] := (eq_inv_of_mul_eq_one_right (Units.ext <| by rw [Units.val_mul, diagGL_two_val', diagGL_two_val']; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])).symm
private lemma proIwahori_mem_K' (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v₁ φ₁) {M : GL (Fin 2) (New.LocField v₁)} (hM : M ∈ New.proIwahori) :
    D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M) ∈ carayolProIwahoriAt D v₁ φ₁ K := by
  obtain ⟨M₀, hM₀'⟩ := New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp hM).1 i j), fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp (New.proIwahori.inv_mem hM)).1 i j)⟩
  refine ⟨(congrArg (fun X ↦ D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom X) ∈ K) hM₀').mp (hmax.1 M₀), ?_⟩
  change Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))) ∈ New.proIwahori
  rw [evalAt_singleQuat_self]; exact (Units.ext (φ₁.apply_symm_apply M.val) : Units.map φ₁.toMonoidHom (Units.map φ₁.symm.toMonoidHom M) = M).symm ▸ hM
private lemma mem_K_of_localIntGL_of_eq_off' (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁)) {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v₁ φ₁) {y k : D.QuatAdelic} (hk : k ∈ K) (hoff : ∀ w ≠ v₁, D.evalAt w y = D.evalAt w k) (hloc : carayolLocalMatrixAt D v₁ φ₁ y ∈ New.localIntGL (Fin 2) v₁) : y ∈ K := by
  have single_mem {x : D.QuatAdelic} (hx : carayolLocalMatrixAt D v₁ φ₁ x ∈ New.localIntGL (Fin 2) v₁) : D.singleQuatUnit v₁ (D.evalAt v₁ x) ∈ K := by
    obtain ⟨M₀, hM₀⟩ := hx; exact (congrArg (D.singleQuatUnit v₁) ((Units.ext (φ₁.symm_apply_apply _) : Units.map φ₁.symm.toMonoidHom (Units.map φ₁.toMonoidHom (D.evalAt v₁ x)) = _).symm.trans (congrArg (Units.map φ₁.symm.toMonoidHom) hM₀.symm))) ▸ hmax.1 M₀
  exact (quatAdelic_ext_dual fun w ↦ by rcases eq_or_ne w v₁ with rfl | hw <;> [simp [evalAt_singleQuat_self]; simp [hoff w hw, evalAt_singleQuat_ne hw]] : y = D.singleQuatUnit v₁ (D.evalAt v₁ y) * ((D.singleQuatUnit v₁ (D.evalAt v₁ k))⁻¹ * k)) ▸ K.mul_mem (single_mem hloc) (K.mul_mem (K.inv_mem (single_mem (hmax.2 k hk))) hk)

lemma indefQuatHecke_lower_eq_sum (D : QuatAlg F) (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v₁ φ₁) (d : (New.LocField v₁)ˣ) (hd_le : Valued.v ((New.uniformizer v₁).val * d.val⁻¹) ≤ 1)
    {ι : Type*} [Fintype ι] (b : ι → New.LocInt v₁) (hb_inj : ∀ i j, i ≠ j → ¬ Valued.v (d.val * ((b j : New.LocField v₁) - b i)) < 1)
    (hb_cov : ∀ c e : New.LocInt v₁, Valued.v e.val = 1 → ∃ i, Valued.v (d.val * (c.val - (b i : New.LocField v₁) * e.val)) < 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : UpperHalfPlane → D.QuatAdelic → V) (hfK : ∀ u ∈ carayolProIwahoriAt D v₁ φ₁ K, ∀ z g, f z (g * u) = f z g) :
    let K' := carayolProIwahoriAt D v₁ φ₁ K; let rep (i : ι) := D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL ((New.uniformizer v₁).val * b i) * TauCeti.diagGL ![d, New.uniformizer v₁]))
    (∀ z g, indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ d (New.uniformizer v₁)) K' f z g = ∑ i : ι, f z (g * rep i)) ∧ (∀ u ∈ K', ∀ z g, indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ d (New.uniformizer v₁)) K' f z (g * u) = indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ d (New.uniformizer v₁)) K' f z g) := by
  let K' := carayolProIwahoriAt D v₁ φ₁ K; let ϖ := New.uniformizer v₁; let g₀ := D.diagAtPlace v₁ φ₁ d ϖ; let reps (i : ι) := D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * b i) * TauCeti.diagGL ![d, ϖ]))
  have hloc_s (M : GL (Fin 2) (New.LocField v₁)) : carayolLocalMatrixAt D v₁ φ₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M)) = M := Units.ext <| by change φ₁ (D.evalAt v₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))).val = M.val; rw [evalAt_singleQuat_self]; exact φ₁.apply_symm_apply _
  have hloc_d (x y : (New.LocField v₁)ˣ) : carayolLocalMatrixAt D v₁ φ₁ (D.diagAtPlace v₁ φ₁ x y) = TauCeti.diagGL ![x, y] := hloc_s _
  have hmem (i : ι) : reps i ∈ DoubleCoset.doubleCoset g₀ (K' : Set D.QuatAdelic) K' := DoubleCoset.mem_doubleCoset.mpr ⟨_, proIwahori_mem_K' D v₁ φ₁ hmax (lowerUniGL_mem_proIwahori (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one' v₁) (b i).prop)), 1, K'.one_mem, by simp [reps, g₀, QuatAlg.diagAtPlace, map_mul, ϖ]⟩
  have hinj : Function.Injective fun i ↦ (reps i : D.QuatAdelic ⧸ K') := fun i j hq ↦ by
    by_contra hne; have hev : (carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * reps j)).val 1 0 = d.val * ((b j : New.LocField v₁) - b i) := by simp only [reps, map_mul, map_inv, hloc_s, _root_.mul_inv_rev, diagGL_two_inv', Units.val_mul, diagGL_two_val', lowerUniGL, Matrix.mul_apply, Fin.sum_univ_two]; simp [Matrix.of_apply]; field_simp [ϖ.ne_zero]; ring
    exact hb_inj i j hne (hev ▸ (New.mem_proIwahori.mp (QuotientGroup.eq.mp hq).2).2.1 1 0 (by decide))
  have hcover : ∀ k ∈ K', ∃ i, (reps i : D.QuatAdelic ⧸ K') = ((k * g₀ : D.QuatAdelic) : D.QuatAdelic ⧸ K') := fun k hk ↦ by
    obtain ⟨hk_int, hk_below, hk_diag⟩ := New.mem_proIwahori.mp hk.2; let M := carayolLocalMatrixAt D v₁ φ₁ k
    obtain ⟨i, hi_cov⟩ := hb_cov ⟨ϖ.val⁻¹ * M.val 1 0, New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr (hk_below 1 0 (by decide)))⟩ ⟨M.val 0 0, hk_int 0 0⟩ (val_unit_of_sub_lt_one' (hk_diag 0))
    have hmat : (carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * (k * g₀))).val = !![M.val 0 0, ϖ.val * d.val⁻¹ * M.val 0 1; d.val * (ϖ.val⁻¹ * M.val 1 0 - (b i : New.LocField v₁) * M.val 0 0), M.val 1 1 - ϖ.val * (b i : New.LocField v₁) * M.val 0 1] := by
      refine funext fun p ↦ funext fun q ↦ ?_; simp only [reps, g₀, map_mul, map_inv, hloc_s, hloc_d, _root_.mul_inv_rev, diagGL_two_inv', Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lowerUniGL, diagGL_two_val']; fin_cases p <;> fin_cases q <;> dsimp only <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M] <;> field_simp [d.ne_zero, ϖ.ne_zero] <;> ring
    have hv_le : Valued.v ϖ.val * Valued.v d.val⁻¹ ≤ 1 := by rw [← map_mul]; exact hd_le
    have h01 : Valued.v ((carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * (k * g₀))).val 0 1) ≤ 1 := by rw [hmat]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]; exact mul_le_one' hv_le (hk_int 0 1)
    have hv_loc : carayolLocalMatrixAt D v₁ φ₁ ((reps i)⁻¹ * (k * g₀)) ∈ New.proIwahori := New.mem_proIwahori.mpr
      ⟨fun p q ↦ by fin_cases p <;> fin_cases q <;> [exact (by rw [hmat]; exact hk_int 0 0); exact h01; exact (by rw [hmat]; exact hi_cov.le); exact (by rw [hmat]; simpa using Valued.v.map_sub_le (hk_int 1 1) (by rw [map_mul, map_mul]; exact mul_le_one' (mul_le_one' (v_uniformizer_lt_one' v₁).le (b i).prop) (hk_int 0 1)))],
       fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp only [Fin.lt_def] at hpq <;> first | exact (by rw [hmat]; exact hi_cov) | contradiction,
       fun p ↦ by fin_cases p <;> [(rw [hmat]; exact hk_diag 0); (rw [hmat]; simp [show M.val 1 1 - ϖ.val * (b i : New.LocField v₁) * M.val 0 1 - 1 = (M.val 1 1 - 1) - ϖ.val * ((b i : New.LocField v₁) * M.val 0 1) by ring]; exact Valued.v.map_sub_lt (hk_diag 1) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one' v₁) (by rw [map_mul]; exact mul_le_one' (b i).prop (hk_int 0 1))))]⟩
    exact ⟨i, QuotientGroup.eq.mpr ⟨mem_K_of_localIntGL_of_eq_off' D v₁ φ₁ hmax hk.1 (fun w hw ↦ by simp [reps, g₀, QuatAlg.diagAtPlace, map_mul, map_inv, evalAt_singleQuat_ne hw]) (New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp hv_loc).1 i j), fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp (New.proIwahori.inv_mem hv_loc)).1 i j)⟩), hv_loc⟩⟩
  choose ψ hψ using fun w : DoubleCoset.DecompQuotient K' K' g₀ ↦ hcover w.out w.out.2
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h ↦ DoubleCoset.mk_out_mul_injective K' K' g₀ ((hψ w₁).symm.trans ((congrArg (fun i ↦ (reps i : D.QuatAdelic ⧸ K')) h).trans (hψ w₂)))
  have hψ_surj : Function.Surjective ψ := fun i ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp (hmem i); let w : DoubleCoset.DecompQuotient K' K' g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩; obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul _ (⟨k₁, hk₁⟩ : K')
    have hq : ((w.out : D.QuatAdelic) * g₀ : D.QuatAdelic ⧸ K') = reps i := by rw [QuotientGroup.eq, heq, show (w.out : D.QuatAdelic) = k₁ * n by simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn, show (k₁ * (n : D.QuatAdelic) * g₀)⁻¹ * (k₁ * g₀ * k₂) = (g₀⁻¹ * (n : D.QuatAdelic) * g₀)⁻¹ * k₂ by group]; exact K'.mul_mem (K'.inv_mem (DoubleCoset.conj_mem_of_stabilizer g₀ n)) hk₂
    exact ⟨w, hinj ((hψ w).trans hq)⟩
  have : Finite (DoubleCoset.DecompQuotient K' K' g₀) := Finite.of_injective ψ hψ_inj; let : Fintype (DoubleCoset.DecompQuotient K' K' g₀) := Fintype.ofFinite _
  have hsum (z : UpperHalfPlane) (g : D.QuatAdelic) : indefQuatHeckeOp g₀ K' f z g = ∑ i : ι, f z (g * reps i) := by
    change (quatHeckeOp g₀ K' (f z)) g = ∑ i : ι, f z (g * reps i); rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]; refine Fintype.sum_bijective ψ ⟨hψ_inj, hψ_surj⟩ _ _ fun w ↦ ?_
    have hu : (reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g₀) ∈ K' := QuotientGroup.eq.mp (hψ w); change f z (g * ((w.out : D.QuatAdelic) * g₀)) = f z (g * reps (ψ w)); rw [show (w.out : D.QuatAdelic) * g₀ = reps (ψ w) * ((reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g₀)) by group, ← mul_assoc, hfK _ hu]
  refine ⟨hsum, fun u hu z g ↦ ?_⟩; rw [hsum z (g * u), hsum z g]
  choose σ hσ using fun i : ι ↦ show ∃ j : ι, (reps j)⁻¹ * (u * reps i) ∈ K' by obtain ⟨j, hj⟩ := hcover _ (K'.mul_mem hu (proIwahori_mem_K' D v₁ φ₁ hmax (lowerUniGL_mem_proIwahori (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one' v₁) (b i).prop)))); exact ⟨j, QuotientGroup.eq.mp (by simpa [reps, g₀, QuatAlg.diagAtPlace, map_mul, mul_assoc] using hj)⟩
  exact Fintype.sum_bijective σ (Finite.injective_iff_bijective.mp fun i j hij ↦ hinj <| QuotientGroup.eq.mpr <| by rw [show (reps i)⁻¹ * reps j = ((reps (σ i))⁻¹ * (u * reps i))⁻¹ * ((reps (σ i))⁻¹ * (u * reps j)) by group]; exact K'.mul_mem (K'.inv_mem (hσ i)) (hij ▸ hσ j)) _ _ fun i ↦ by rw [show g * u * reps i = g * reps (σ i) * ((reps (σ i))⁻¹ * (u * reps i)) by group, hfK _ (hσ i)]
theorem carayol_not_isNilpotent_utInv_comp [NumberField.IsTotallyReal F] {D : QuatAlg F} {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀}
    {w : QuatWeight F} {K : Subgroup D.QuatAdelic} (v₁ : New.FinPlace F) (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (hmax : IsMaximalCompactAt D K v₁ φ₁) {f_D : IndefQuatFn D τ₀ w} (hf_mem : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0) {a_T a_S : ℂ}
    (ha_T : indefQuatHeckeT D v₁ φ₁ K f_D = a_T • f_D) (ha_S : ∀ z : UpperHalfPlane, quatRightTranslate (D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁)) (f_D z) = a_S • f_D z) :
    let K' := carayolProIwahoriAt D v₁ φ₁ K; let f_D'' := indefQuatRightTranslate (D.diagAtPlace v₁ φ₁ 1 (New.uniformizer v₁)) f_D
    let U₁_neg := indefQuatHeckeOp (D.diagAtPlace v₁ φ₁ 1 (New.uniformizer v₁)) K' (V := IndefWeightSpace F τ₀ w); let U_t_neg := indefQuatHeckeUtInv D v₁ φ₁ K' (V := IndefWeightSpace F τ₀ w)
    (U₁_neg f_D = (v₁.q : ℂ) • f_D'') ∧ (U₁_neg f_D'' = a_T • f_D'' - a_S • f_D) ∧
    (∀ f, (∀ u ∈ K', ∀ z g, f z (g * u) = f z g) → quatSphericalS D v₁ φ₁ (U_t_neg f) = U₁_neg (U₁_neg f)) ∧
    (∀ (P : (UpperHalfPlane → D.QuatAdelic → IndefWeightSpace F τ₀ w) →ₗ[ℂ] _), P f_D = f_D → P f_D'' = f_D'' → ¬ IsNilpotent (U_t_neg ∘ₗ P)) := by
  intro K' f_D'' U₁_neg U_t_neg; let ϖ := New.uniformizer v₁; let : Fintype (New.ResField v₁) := Fintype.ofFinite _
  have hf_K' : ∀ u ∈ K', ∀ z g, f_D z (g * u) = f_D z g := fun u hu ↦ hf_mem.2.1 u (carayolProIwahoriAt_le _ _ _ _ hu)
  have hf''_K' := (diagAtPlace_one_varpi_mem_proIwahori_forms v₁ φ₁ hmax hf_mem).2.1
  have hU1 (f : IndefQuatFn D τ₀ w) (hfK : ∀ u ∈ K', ∀ z g, f z (g * u) = f z g) : (∀ z g, U₁_neg f z g = ∑ r : New.ResField v₁, f z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * resSec' v₁ r) * TauCeti.diagGL ![1, ϖ])))) ∧ (∀ u ∈ K', ∀ z g, U₁_neg f z (g * u) = U₁_neg f z g) :=
    indefQuatHecke_lower_eq_sum D v₁ φ₁ hmax (1 : (New.LocField v₁)ˣ) (by rw [Units.val_one, inv_one, mul_one]; exact (v_uniformizer_lt_one' v₁).le) (resSec' v₁)
      (fun r₁ r₂ hne hlt ↦ hne <| resSec_eq_of_val_sub_lt_one' (by simpa using hlt)) (fun c e he ↦ by obtain ⟨r, hr⟩ := resSec_sub_mul_lt_one' c e he; exact ⟨r, by simpa using hr⟩) f hfK
  have hU1_fD : U₁_neg f_D = (v₁.q : ℂ) • f_D'' := by
    refine funext fun z ↦ funext fun g ↦ ?_; rw [(hU1 f_D hf_K').1 z g]
    have hterm (r : New.ResField v₁) : f_D z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * resSec' v₁ r) * TauCeti.diagGL ![1, ϖ]))) = f_D'' z g := by
      have heq : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * resSec' v₁ r) * TauCeti.diagGL ![1, ϖ])) = D.diagAtPlace v₁ φ₁ 1 ϖ * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (resSec' v₁ r : New.LocField v₁))) := by
        simp only [QuatAlg.diagAtPlace, ← map_mul]; congr 2; apply Units.ext; rw [Units.val_mul, Units.val_mul, diagGL_two_val']; ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUniGL, Matrix.mul_apply, Fin.sum_univ_two]
      have hK_low : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (resSec' v₁ r : New.LocField v₁))) ∈ K := by
        let M₀ : GL (Fin 2) (New.LocInt v₁) := ⟨!![1, 0; resSec' v₁ r, 1], !![1, 0; -(resSec' v₁ r), 1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        have heqM : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (New.LocInt v₁).subtype M₀)) = D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (resSec' v₁ r : New.LocField v₁))) := by congr 2; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, lowerUniGL]
        rw [← heqM]; exact hmax.1 M₀
      rw [heq, ← mul_assoc, hf_mem.2.1 _ hK_low]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, New.card_ResField, ← Nat.cast_smul_eq_nsmul ℂ]; rfl
  have hU1_fD'' : U₁_neg f_D'' = a_T • f_D'' - a_S • f_D := by
    let upperUni (b : New.LocField v₁) : GL (Fin 2) (New.LocField v₁) := ⟨!![1, b; 0, 1], !![1, -b; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let L_inf : CarayolDim1Subspace v₁ := ⟨Submodule.span _ {![0, 1]}, finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 1))⟩; let L_r (r : New.ResField v₁) : CarayolDim1Subspace v₁ := ⟨Submodule.span _ {![1, -r]}, finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))⟩
    have hL_ne (r) : L_inf ≠ L_r r := fun h ↦ by obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (![1, -r] : Fin 2 → New.ResField v₁) ∈ L_inf.1 from (congrArg Subtype.val h) ▸ Submodule.subset_span (Set.mem_singleton _)); have hc0 := congrFun hc 0; simp at hc0
    have hL_inj : Function.Injective L_r := fun r₁ r₂ h ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (![1, -r₂] : Fin 2 → New.ResField v₁) ∈ (L_r r₁).1 from (congrArg Subtype.val h) ▸ Submodule.subset_span (Set.mem_singleton _))
      have hc0 : c = 1 := (by have h0 := congrFun hc 0; simp at h0; exact h0); have hc1 := congrFun hc 1; simp [hc0] at hc1; exact hc1
    let optMap : Option (New.ResField v₁) → CarayolDim1Subspace v₁ | none => L_inf | some r => L_r r
    have hL_surj : Function.Surjective optMap := fun L ↦ by
      obtain ⟨v, hv_mem, hv0⟩ : ∃ v ∈ L.1, v ≠ 0 := by by_contra hall; push Not at hall; have h := L.2; rw [(Submodule.eq_bot_iff L.1).mpr hall, finrank_bot] at h; omega
      have hspan := (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)) (by rw [L.2, finrank_span_singleton hv0])).symm
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption); exact ⟨none, Subtype.ext (hspan.trans <| Submodule.span_singleton_eq_span_singleton.mpr ⟨(Units.mk0 (v 1) h1)⁻¹, funext fun i ↦ by fin_cases i <;> [exact (by change (v 1)⁻¹ * v 0 = 0; simp [h0]); exact inv_mul_cancel₀ h1]⟩).symm⟩
      · exact ⟨some (-(v 1 / v 0)), Subtype.ext (hspan.trans <| Submodule.span_singleton_eq_span_singleton.mpr ⟨(Units.mk0 (v 0) h0)⁻¹, funext fun i ↦ by fin_cases i <;> [exact inv_mul_cancel₀ h0; exact (by change (v 0)⁻¹ * v 1 = -(-(v 1 / v 0)); rw [neg_neg, div_eq_mul_inv, mul_comm])]⟩).symm⟩
    have hr0 : New.residueOrZero (0 : New.LocField v₁) = 0 := by rw [show (0 : New.LocField v₁) = (0 : New.LocInt v₁).val by rfl, New.residueOrZero_coe, map_zero]
    have hr1 : New.residueOrZero (1 : New.LocField v₁) = 1 := by rw [show (1 : New.LocField v₁) = (1 : New.LocInt v₁).val by rfl, New.residueOrZero_coe, map_one]
    have hrϖ : New.residueOrZero (ϖ.val : New.LocField v₁) = 0 := by rw [show ϖ.val = (⟨ϖ.val, (v_uniformizer_lt_one' v₁).le⟩ : New.LocInt v₁).val by rfl, New.residueOrZero_coe]; exact New.residue_eq_zero_iff_valuation_lt_one.mpr (v_uniformizer_lt_one' v₁)
    refine funext fun z ↦ funext fun g ↦ ?_
    have hT_at : a_T • f_D'' z g = (indefQuatHeckeT D v₁ φ₁ K f_D) z (g * D.diagAtPlace v₁ φ₁ 1 ϖ) := by have h1 := congrFun (congrFun ha_T z) (g * D.diagAtPlace v₁ φ₁ 1 ϖ); rw [Pi.smul_apply, Pi.smul_apply] at h1; exact h1.symm
    have hcoset (L : CarayolDim1Subspace v₁) (x : D.QuatAdelic) (hx_off : ∀ w ≠ v₁, D.evalAt w x = 1) (hx_mem : New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ x)) ∈ New.basicDoubleCoset (Fin 2) v₁ 1)
        (hx_ker : New.residueKer (New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ x))).val = L.1) (g' : D.QuatAdelic) : f_D z (g' * carayolCosetElem D v₁ φ₁ L.1) = f_D z (g' * x) := by
      obtain ⟨M₀, hM₀⟩ := (New.mul_inv_mem_localIntGL_iff hx_mem (carayolCosetElem_local_props D v₁ φ₁ L.1).2.1).mpr (hx_ker.trans (carayolCosetElem_local_props D v₁ φ₁ L.1).2.2.symm)
      have hK : x⁻¹ * carayolCosetElem D v₁ φ₁ L.1 ∈ K := (show x⁻¹ * carayolCosetElem D v₁ φ₁ L.1 = D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (New.transposeGL (Matrix.GeneralLinearGroup.map (New.LocInt v₁).subtype M₀⁻¹))) from quatAdelic_ext_dual fun w ↦ by
        rcases eq_or_ne w v₁ with rfl | hw
        · have hM_loc : Units.map φ₁.toMonoidHom (D.evalAt w (x⁻¹ * carayolCosetElem D w φ₁ L.1)) = New.transposeGL (Matrix.GeneralLinearGroup.map (New.LocInt w).subtype M₀⁻¹) := by
            have hanti (U : GL (Fin 2) (New.LocField w)) : (New.transposeGL U)⁻¹ = New.transposeGL U⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by simp [New.val_transposeGL, ← Matrix.transpose_mul]))
            have htmul (U V : GL (Fin 2) (New.LocField w)) : New.transposeGL U * New.transposeGL V = New.transposeGL (V * U) := Units.ext (by simp [New.val_transposeGL, Matrix.transpose_mul])
            have htrtr (U : GL (Fin 2) (New.LocField w)) : New.transposeGL (New.transposeGL U) = U := Units.ext (by simp [New.val_transposeGL])
            have h0 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ New.transposeGL M⁻¹) hM₀
            rw [_root_.mul_inv_rev, inv_inv, hanti, htmul, htrtr] at h0
            rw [map_mul, map_mul, map_inv, map_inv, map_inv]; exact h0.symm
          rw [evalAt_singleQuat_self]; exact (Units.ext (φ₁.symm_apply_apply _) : Units.map φ₁.symm.toMonoidHom (Units.map φ₁.toMonoidHom _) = _).symm.trans (congrArg (Units.map φ₁.symm.toMonoidHom) hM_loc)
        · simp [map_mul, map_inv, hx_off w hw, (carayolCosetElem_local_props D v₁ φ₁ L.1).1 w hw, evalAt_singleQuat_ne hw]) ▸ hmax.1 (New.transposeGL M₀⁻¹)
      rw [show g' * carayolCosetElem D v₁ φ₁ L.1 = (g' * x) * (x⁻¹ * carayolCosetElem D v₁ φ₁ L.1) by group]; exact hf_mem.2.1 _ hK z (g' * x)
    have hL_inf : f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ * carayolCosetElem D v₁ φ₁ L_inf.1) = f_D'' z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * resSec' v₁ 0) * TauCeti.diagGL ![1, ϖ]))) := by
      have hL := hcoset L_inf (D.diagAtPlace v₁ φ₁ 1 ϖ) (fun w hw ↦ evalAt_singleQuat_ne hw _) (by rw [show New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.diagAtPlace v₁ φ₁ 1 ϖ))) = New.diagGL (fun i : Fin 2 ↦ if i ∈ ({1} : Finset (Fin 2)) then ϖ else 1) by ext i j; fin_cases i <;> fin_cases j <;> simp [QuatAlg.diagAtPlace, evalAt_singleQuat_self]]; simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v₁) ({1} : Finset (Fin 2)))
        (by refine SetLike.ext fun v ↦ ?_; have hM : (New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.diagAtPlace v₁ φ₁ 1 ϖ)))).val = !![1, 0; 0, ϖ.val] := by refine funext fun i ↦ funext fun j ↦ ?_; simp [QuatAlg.diagAtPlace, evalAt_singleQuat_self, New.transposeGL]; fin_cases i <;> fin_cases j <;> simp
            simp only [New.residueKer, LinearMap.mem_ker, hM, L_inf, Submodule.mem_span_singleton]; simp [hr0, hr1, hrϖ, funext_iff, Fin.forall_fin_two]; exact eq_comm) (g * D.diagAtPlace v₁ φ₁ 1 ϖ)
      have hb0_lt : Valued.v (resSec' v₁ 0 : New.LocField v₁) < 1 := New.residue_eq_zero_iff_valuation_lt_one.mp (residue_resSec' v₁ 0)
      let c0 : New.LocInt v₁ := ⟨-(ϖ.val⁻¹ * (resSec' v₁ 0 : New.LocField v₁)), New.mem_LocInt.mpr (by rw [Valuation.map_neg]; exact New.v_uniformizer_inv_mul_le_one_iff.mpr hb0_lt)⟩
      have hmul_k : D.diagAtPlace v₁ φ₁ 1 ϖ * D.diagAtPlace v₁ φ₁ 1 ϖ = D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * resSec' v₁ 0) * TauCeti.diagGL ![1, ϖ])) * D.diagAtPlace v₁ φ₁ 1 ϖ * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL c0.val)) := by
        dsimp only [QuatAlg.diagAtPlace]; rw [← (D.singleQuatUnit v₁).map_mul, ← (D.singleQuatUnit v₁).map_mul, ← (D.singleQuatUnit v₁).map_mul, ← (Units.map φ₁.symm.toMonoidHom).map_mul, ← (Units.map φ₁.symm.toMonoidHom).map_mul, ← (Units.map φ₁.symm.toMonoidHom).map_mul]
        congr 2; apply Units.ext; simp only [Units.val_mul, diagGL_two_val']; refine funext fun i ↦ funext fun j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [lowerUniGL, Matrix.mul_apply, Fin.sum_univ_two, c0]; field_simp [ϖ.ne_zero]; ring
      have hK0 : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL c0.val)) ∈ K := by
        let M₀ : GL (Fin 2) (New.LocInt v₁) := ⟨!![1, 0; c0, 1], !![1, 0; -c0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        have heq : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (New.LocInt v₁).subtype M₀)) = D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL c0.val)) := by congr 2; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, lowerUniGL]
        rw [← heq]; exact hmax.1 M₀
      rw [hL, mul_assoc, hmul_k, ← mul_assoc, hf_mem.2.1 _ hK0, ← mul_assoc]; rfl
    let _ := Classical.decEq (New.ResField v₁)
    have hL_split : (∑ r : New.ResField v₁, f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ * carayolCosetElem D v₁ φ₁ (L_r r).1)) = a_S • f_D z g + ∑ r ∈ Finset.univ.erase (0 : New.ResField v₁), f_D'' z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * resSec' v₁ r) * TauCeti.diagGL ![1, ϖ]))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : New.ResField v₁))]; congr 1
      · have hL0 := hcoset (L_r 0) (D.diagAtPlace v₁ φ₁ ϖ 1) (fun w hw ↦ evalAt_singleQuat_ne hw _) (by rw [show New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.diagAtPlace v₁ φ₁ ϖ 1))) = New.diagGL (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then ϖ else 1) by ext i j; fin_cases i <;> fin_cases j <;> simp [QuatAlg.diagAtPlace, evalAt_singleQuat_self]]; simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v₁) ({0} : Finset (Fin 2)))
          (by refine SetLike.ext fun v ↦ ?_; have hM : (New.transposeGL (Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.diagAtPlace v₁ φ₁ ϖ 1)))).val = !![ϖ.val, 0; 0, 1] := by refine funext fun i ↦ funext fun j ↦ ?_; simp [QuatAlg.diagAtPlace, evalAt_singleQuat_self, New.transposeGL]; fin_cases i <;> fin_cases j <;> simp
              simp only [New.residueKer, LinearMap.mem_ker, hM, L_r, Submodule.mem_span_singleton]; simp [hr0, hr1, hrϖ, funext_iff, Fin.forall_fin_two]; exact eq_comm) (g * D.diagAtPlace v₁ φ₁ 1 ϖ)
        rw [hL0, mul_assoc, show D.diagAtPlace v₁ φ₁ 1 ϖ * D.diagAtPlace v₁ φ₁ ϖ 1 = D.diagAtPlace v₁ φ₁ ϖ ϖ from by dsimp only [QuatAlg.diagAtPlace]; rw [← (D.singleQuatUnit v₁).map_mul, ← (Units.map φ₁.symm.toMonoidHom).map_mul]; congr 2; apply Units.ext; rw [Units.val_mul, diagGL_two_val', diagGL_two_val']; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]]; exact congrFun (ha_S z) g
      · symm; refine Finset.sum_bij (fun r _ ↦ r⁻¹) (fun r hr ↦ by simpa using hr) (fun r _ r' _ h ↦ inv_injective h) (fun r hr ↦ ⟨r⁻¹, by simpa using hr, inv_inv r⟩) fun r hr ↦ ?_
        let ur := resSec' v₁ r
        have hr0' : r ≠ 0 := (Finset.mem_erase.mp hr).1; have hu_val : Valued.v (ur : New.LocField v₁) = 1 := by by_contra hv1; exact hr0' ((residue_resSec' v₁ r).symm.trans (New.residue_eq_zero_iff_valuation_lt_one.mpr (lt_of_le_of_ne (New.mem_LocInt.mp ur.prop) hv1)))
        have hu_ne : (ur : New.LocField v₁) ≠ 0 := fun h0 ↦ by simp [h0] at hu_val
        let ur_inv : New.LocInt v₁ := ⟨ur.val⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hu_val, inv_one])⟩
        let Kr : GL (Fin 2) (New.LocInt v₁) := ⟨!![⟨ϖ.val, (v_uniformizer_lt_one' v₁).le⟩, ur_inv; -ur, 0], !![0, -ur_inv; ur, ⟨ϖ.val, (v_uniformizer_lt_one' v₁).le⟩],
          by refine Matrix.ext fun i j ↦ Subtype.ext ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ur_inv, mul_comm]; all_goals exact mul_inv_cancel₀ hu_ne,
          by refine Matrix.ext fun i j ↦ Subtype.ext ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ur_inv, mul_comm]; all_goals exact mul_inv_cancel₀ hu_ne⟩
        let M_x := upperUni ur_inv.val * TauCeti.diagGL ![ϖ, 1]; let x := D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M_x)
        have hloc_x : Units.map φ₁.toMonoidHom (D.evalAt v₁ x) = M_x := Units.ext <| by rw [evalAt_singleQuat_self]; exact φ₁.apply_symm_apply M_x.val
        have hcos := hcoset (L_r r⁻¹) x (fun w hw ↦ evalAt_singleQuat_ne hw _) (by
            rw [hloc_x, New.transposeGL_mem_basicDoubleCoset, ← mul_one M_x]
            refine New.mul_mul_mem_basicDoubleCoset ?_ (New.mem_intGL.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [upperUni], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [upperUni]⟩) (New.localIntGL (Fin 2) v₁).one_mem
            rw [show TauCeti.diagGL ![ϖ, 1] = New.diagGL (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then ϖ else 1) by ext i j; fin_cases i <;> fin_cases j <;> simp]; simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v₁) ({0} : Finset (Fin 2))) (by
            refine SetLike.ext fun v ↦ ?_; rw [hloc_x]
            have hM_r : (New.transposeGL M_x).val = !![ϖ.val, 0; ur_inv.val, 1] := by refine funext fun i ↦ funext fun j ↦ ?_; simp only [New.val_transposeGL, Matrix.transpose_apply, M_x, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, upperUni, diagGL_two_val']; fin_cases i <;> fin_cases j <;> dsimp only <;> simp
            have hres_inv : IsLocalRing.residue (New.LocInt v₁) ur_inv = r⁻¹ := by
              have h1 : IsLocalRing.residue (New.LocInt v₁) ur * IsLocalRing.residue (New.LocInt v₁) ur_inv = 1 := (by rw [← map_mul, show ur * ur_inv = 1 from Subtype.ext (mul_inv_cancel₀ hu_ne), map_one])
              rw [residue_resSec'] at h1; exact mul_left_cancel₀ hr0' (h1.trans (mul_inv_cancel₀ hr0').symm)
            simp only [New.residueKer, LinearMap.mem_ker, hM_r, L_r, Submodule.mem_span_singleton]; simp [hr0, hr1, hrϖ, New.residueOrZero_coe, hres_inv, funext_iff, Fin.forall_fin_two]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩) (g * D.diagAtPlace v₁ φ₁ 1 ϖ)
        have hKr : D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (New.LocInt v₁).subtype Kr)) ∈ K := hmax.1 Kr
        have hKr_val : (Matrix.GeneralLinearGroup.map (New.LocInt v₁).subtype Kr).val = !![ϖ.val, ur_inv.val; -ur.val, 0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
        have hmul : D.diagAtPlace v₁ φ₁ 1 ϖ * x = D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (lowerUniGL (ϖ.val * ur.val) * TauCeti.diagGL ![1, ϖ])) * D.diagAtPlace v₁ φ₁ 1 ϖ * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (New.LocInt v₁).subtype Kr)) := by
          dsimp [x, M_x, QuatAlg.diagAtPlace]; rw [← (D.singleQuatUnit v₁).map_mul, ← (D.singleQuatUnit v₁).map_mul, ← (D.singleQuatUnit v₁).map_mul]; congr 1
          apply Units.ext; simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← map_mul]; congr 1
          simp only [diagGL_two_val', hKr_val]; refine funext fun i ↦ funext fun j ↦ ?_; (fin_cases i <;> fin_cases j <;> simp [upperUni, lowerUniGL, Matrix.mul_apply, Fin.sum_univ_two, ur_inv] <;> field_simp [hu_ne]); ring
        exact (by rw [hcos, mul_assoc, hmul, ← mul_assoc, hf_mem.2.1 _ hKr, ← mul_assoc]; rfl : f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ * carayolCosetElem D v₁ φ₁ (L_r r⁻¹).1) = _) |>.symm
    let e : Option (New.ResField v₁) ≃ CarayolDim1Subspace v₁ := Equiv.ofBijective optMap ⟨fun o₁ o₂ h ↦ by cases o₁ <;> cases o₂ <;> simp only [optMap] at h ⊢ <;> first | exact absurd h (hL_ne _) | exact absurd h.symm (hL_ne _) | exact congrArg some (hL_inj h), hL_surj⟩
    have hT_eq : a_T • f_D'' z g = U₁_neg f_D'' z g + a_S • f_D z g := by
      rw [hT_at, indefQuatHeckeT_eq_sum_carayolDim1Subspace D v₁ φ₁ hmax f_D hf_mem.2.1, ← Equiv.sum_comp e, Fintype.sum_option]
      change f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ * carayolCosetElem D v₁ φ₁ L_inf.1) + ∑ r : New.ResField v₁, f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ * carayolCosetElem D v₁ φ₁ (L_r r).1) = U₁_neg f_D'' z g + a_S • f_D z g
      rw [hL_inf, hL_split, (hU1 f_D'' hf''_K').1 z g, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : New.ResField v₁))]; ring
    exact eq_sub_of_add_eq hT_eq.symm
  have hUt_rel (f : IndefQuatFn D τ₀ w) (hfK : ∀ u ∈ K', ∀ z g, f z (g * u) = f z g) : quatSphericalS D v₁ φ₁ (U_t_neg f) = U₁_neg (U₁_neg f) := by
    let b2 (p : New.ResField v₁ × New.ResField v₁) : New.LocInt v₁ := resSec' v₁ p.1 + ⟨ϖ.val, New.mem_LocInt.mpr (v_uniformizer_lt_one' v₁).le⟩ * resSec' v₁ p.2
    have hUt_sum := (indefQuatHecke_lower_eq_sum D v₁ φ₁ hmax ϖ⁻¹ (by simp [ϖ, New.v_uniformizer, ← WithZero.exp_add]) b2 (fun p₁ p₂ hne hlt ↦ hne <| by
        let d₁ : New.LocField v₁ := (resSec' v₁ p₂.1 : New.LocField v₁) - resSec' v₁ p₁.1; let d₂ : New.LocField v₁ := (resSec' v₁ p₂.2 : New.LocField v₁) - resSec' v₁ p₁.2
        have hlt' : Valued.v (ϖ.val⁻¹ * d₁ + d₂) < 1 := by simpa [d₁, d₂, b2, add_sub_add_comm, mul_add, ← mul_sub, ϖ.ne_zero] using hlt
        have hlt_sum : Valued.v (d₁ + ϖ.val * d₂) < 1 := by rw [show d₁ + ϖ.val * d₂ = ϖ.val * (ϖ.val⁻¹ * d₁ + d₂) by field_simp [ϖ.ne_zero], map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one' v₁) hlt'.le
        have h1 : p₁.1 = p₂.1 := resSec_eq_of_val_sub_lt_one' <| by
          have hd2 : Valued.v (ϖ.val * d₂) < 1 := by rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_uniformizer_lt_one' v₁) (Valued.v.map_sub_le (resSec' v₁ p₂.2).prop (resSec' v₁ p₁.2).prop)
          rw [show (resSec' v₁ p₂.1 : New.LocField v₁) - resSec' v₁ p₁.1 = (d₁ + ϖ.val * d₂) - ϖ.val * d₂ by dsimp [d₁, d₂]; ring]; exact Valued.v.map_sub_lt hlt_sum hd2
        exact Prod.ext h1 (resSec_eq_of_val_sub_lt_one' <| by rw [show d₁ = 0 by simp [d₁, h1], mul_zero, zero_add] at hlt'; exact hlt'))
      (fun c e he ↦ by
        obtain ⟨r₀, hr₀⟩ := resSec_sub_mul_lt_one' c e he; let y : New.LocField v₁ := ϖ.val⁻¹ * (c.val - (resSec' v₁ r₀ : New.LocField v₁) * e.val)
        obtain ⟨r₁, hr₁⟩ := resSec_sub_mul_lt_one' ⟨y, New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr hr₀)⟩ e he; refine ⟨(r₀, r₁), ?_⟩
        have heq : ((ϖ⁻¹ : (New.LocField v₁)ˣ).val * (c.val - (b2 (r₀, r₁) : New.LocField v₁) * e.val)) = y - (resSec' v₁ r₁ : New.LocField v₁) * e.val := by dsimp [b2, y]; rw [Units.val_inv_eq_inv_val]; field_simp [ϖ.ne_zero]; ring
        rw [heq]; exact hr₁) f hfK).1
    refine funext fun z ↦ funext fun g ↦ ?_; change U_t_neg f z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ) = U₁_neg (U₁_neg f) z g; rw [show U_t_neg f z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ) = _ from hUt_sum z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ), (hU1 (U₁_neg f) (hU1 f hfK).2).1 z g, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ ↦ by
      rw [(hU1 f hfK).1 z _]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [mul_assoc, mul_assoc]; congr 2; simp only [QuatAlg.diagAtPlace, ← map_mul]; congr 2; apply Units.ext
      refine funext fun i ↦ funext fun j ↦ ?_; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lowerUniGL, diagGL_two_val']; fin_cases i <;> fin_cases j <;> dsimp only [b2, ϖ] <;> simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [(New.uniformizer v₁).ne_zero]
  have haS_ne := carayol_aS_ne_zero v₁ φ₁ hf_ne ha_S; have hq_ne : ((v₁.q : ℂ) * a_S) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (zero_lt_one.trans v₁.one_lt_q).ne') haS_ne
  have hS_fD'' : quatSphericalS D v₁ φ₁ f_D'' = a_S • f_D'' := funext fun z ↦ funext fun g ↦ by change f_D z (g * D.diagAtPlace v₁ φ₁ ϖ ϖ * D.diagAtPlace v₁ φ₁ 1 ϖ) = a_S • f_D z (g * D.diagAtPlace v₁ φ₁ 1 ϖ); rw [mul_assoc, (diagAtPlace_diag_comm D v₁ φ₁ ϖ _).eq, ← mul_assoc]; exact congrFun (ha_S z) _
  have hS_inj : Function.Injective (quatSphericalS D v₁ φ₁ (V := IndefWeightSpace F τ₀ w)) := fun x y hxy ↦ funext fun z ↦ funext fun g ↦ by simpa [quatSphericalS, quatRightTranslate, mul_assoc, ϖ] using congrFun (congrArg (fun φ ↦ φ z) hxy) (g * (D.diagAtPlace v₁ φ₁ ϖ ϖ)⁻¹)
  have hU1_inj (c₁ c₂ : ℂ) (h0 : U₁_neg (c₁ • f_D + c₂ • f_D'') = 0) : c₁ • f_D + c₂ • f_D'' = 0 := by have hpoly : U₁_neg (U₁_neg (c₁ • f_D + c₂ • f_D'')) - a_T • U₁_neg (c₁ • f_D + c₂ • f_D'') + ((v₁.q : ℂ) * a_S) • (c₁ • f_D + c₂ • f_D'') = 0 := (by simp only [map_add, map_smul, hU1_fD, hU1_fD'', map_sub]; module); rw [h0, map_zero, smul_zero, sub_self, zero_add] at hpoly; exact (smul_eq_zero.mp hpoly).resolve_left hq_ne
  have hpow_gen (P : (UpperHalfPlane → D.QuatAdelic → IndefWeightSpace F τ₀ w) →ₗ[ℂ] _) (hP1 : P f_D = f_D) (hP2 : P f_D'' = f_D'') (m : ℕ) : ∃ c₁ c₂ : ℂ, ((U_t_neg ∘ₗ P) ^ m) f_D = c₁ • f_D + c₂ • f_D'' ∧ ((U_t_neg ∘ₗ P) ^ m) f_D ≠ 0 := by
    induction m with | zero => exact ⟨1, 0, by simp, hf_ne⟩ | succ m ih =>
      obtain ⟨c₁, c₂, hm_eq, hm_ne⟩ := ih; let f := c₁ • f_D + c₂ • f_D''; have hPf : P f = f := by simp [f, map_add, map_smul, hP1, hP2]
      have hfK : ∀ u ∈ K', ∀ z g, f z (g * u) = f z g := fun u hu z g ↦ by dsimp [f, f_D'']; rw [hf_K' u hu z g, hf''_K' u hu z g]
      have hS_U1 (d₁ d₂ : ℂ) : quatSphericalS D v₁ φ₁ (d₁ • f_D + d₂ • f_D'') = a_S • (d₁ • f_D + d₂ • f_D'') := by rw [map_add, map_smul, map_smul, show quatSphericalS D v₁ φ₁ f_D = a_S • f_D from funext fun z ↦ ha_S z, hS_fD'']; module
      have hU1_eq : U₁_neg f = (-c₂ * a_S) • f_D + (c₁ * (v₁.q : ℂ) + c₂ * a_T) • f_D'' := by simp only [f, map_add, map_smul, hU1_fD, hU1_fD'']; module
      have hU2_eq : U₁_neg (U₁_neg f) = (-(c₁ * (v₁.q : ℂ) + c₂ * a_T) * a_S) • f_D + ((-c₂ * a_S) * (v₁.q : ℂ) + (c₁ * (v₁.q : ℂ) + c₂ * a_T) * a_T) • f_D'' := by rw [hU1_eq]; simp only [map_add, map_smul, hU1_fD, hU1_fD'']; module
      have hUt_eq : U_t_neg f = a_S⁻¹ • U₁_neg (U₁_neg f) := hS_inj (by rw [hUt_rel f hfK, map_smul, hU2_eq, hS_U1, ← hU2_eq, smul_smul, inv_mul_cancel₀ haS_ne, one_smul])
      refine ⟨a_S⁻¹ * (-(c₁ * (v₁.q : ℂ) + c₂ * a_T) * a_S), a_S⁻¹ * ((-c₂ * a_S) * (v₁.q : ℂ) + (c₁ * (v₁.q : ℂ) + c₂ * a_T) * a_T), by rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply, hm_eq, hPf, hUt_eq, hU2_eq, smul_add, smul_smul, smul_smul], by rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply, hm_eq, hPf, hUt_eq]; exact fun h0 ↦ hm_ne <| hm_eq ▸ hU1_inj c₁ c₂ (by rw [hU1_eq]; exact hU1_inj _ _ (by rw [← hU1_eq]; exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero haS_ne)))⟩
  exact ⟨hU1_fD, hU1_fD'', hUt_rel, fun P hP1 hP2 ⟨N, hN⟩ ↦ by obtain ⟨_, _, _, hne⟩ := hpow_gen P hP1 hP2 N; exact hne (by rw [hN, LinearMap.zero_apply])⟩
end Lib.HilbertGalois.Carayol
