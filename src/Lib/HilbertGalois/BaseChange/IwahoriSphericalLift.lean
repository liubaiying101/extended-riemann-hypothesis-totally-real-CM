module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.IwahoriSphericalHelpers
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Carayol.HeckeCorrespondence
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Spherical lift from Iwahori level for unramified local central character

Re-exports `IwahoriSphericalHelpers` and lifts `Q.f_D` from `Γ₀(v)` to a nonzero
`GL₂(𝓞_v)`-spherical eigenform `f_sph = (1 + T_w) Q.f_D` with `T_v`-eigenvalue
`ι Q.α_v + v.q * ω(ϖ_v) / ι Q.α_v`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section IwahoriSpherical

variable {F : Type} [Field F] [NumberField F]

private def locEmb (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    GL (Fin 2) (New.LocField v) →* D.QuatAdelic := (D.singleQuatUnit v).comp (Units.map φ_v.symm.toMonoidHom)
private def locProj (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    D.QuatAdelic →* GL (Fin 2) (New.LocField v) := (Units.map φ_v.toMonoidHom).comp (D.evalAt v)

private lemma evalAt_singleQuatUnit_self (D : QuatAlg F) (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)
private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])
private lemma locProj_locEmb (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (g : GL (Fin 2) (New.LocField v)) :
    locProj D v φ_v (locEmb D v φ_v g) = g := by ext i j; simp [locProj, locEmb, evalAt_singleQuatUnit_self]
private lemma eq_of_forall_evalAt (D : QuatAlg F) {x y : D.QuatAdelic} (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y := Units.ext (QuaternionAlgebra.ext
  (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
  (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w)))
private lemma commute_locEmb_of_evalAt_eq_one (D : QuatAlg F) {v : New.FinPlace F} (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {k : D.QuatAdelic} (hk : D.evalAt v k = 1) (g : GL (Fin 2) (New.LocField v)) : Commute k (locEmb D v φ_v g) :=
  eq_of_forall_evalAt D fun w ↦ by by_cases hw : w = v <;> [(subst hw; simp [hk]); simp [locEmb, evalAt_singleQuatUnit_ne D hw]]

private lemma continuous_mul_quatAdelic (D : QuatAlg F) : Continuous (fun p : D.QuatAdelic × D.QuatAdelic ↦ p.1 * p.2) := by
  have h0 : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) := continuous_induced_dom
  have hre : Continuous fun y : D.AdelicRing ↦ y.re := (continuous_apply 0).comp h0
  have himI : Continuous fun y : D.AdelicRing ↦ y.imI := (continuous_apply 1).comp h0
  have himJ : Continuous fun y : D.AdelicRing ↦ y.imJ := (continuous_apply 2).comp h0
  have himK : Continuous fun y : D.AdelicRing ↦ y.imK := (continuous_apply 3).comp h0
  have hmul : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.1 * p.2 := by
    rw [continuous_induced_rng, continuous_pi_iff]; intro i; fin_cases i <;>
      simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> fun_prop
  let : ContinuousMul D.AdelicRing := ⟨hmul⟩; exact continuous_mul
private lemma isOpen_of_le_open {D : QuatAlg F} {H K : Subgroup D.QuatAdelic} (hHK : H ≤ K) (hH : IsOpen (H : Set D.QuatAdelic)) : IsOpen (K : Set D.QuatAdelic) := by
  have hu : (K : Set D.QuatAdelic) = ⋃ g ∈ K, (fun x ↦ g⁻¹ * x) ⁻¹' (H : Set D.QuatAdelic) := by ext x; refine ⟨fun hx ↦ Set.mem_biUnion hx (by simp [H.one_mem]), fun hx ↦ ?_⟩; obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.mp hx; simpa [mul_assoc] using K.mul_mem hg (hHK hxg)
  rw [hu]; exact isOpen_biUnion fun g _ ↦ hH.preimage ((continuous_mul_quatAdelic D).comp (continuous_const.prodMk continuous_id))
private lemma isLocalLevelAt_replaceLocalLevel (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {L₁ L₂ : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D K v φ_v L₁) (hL : L₁ ≤ L₂) : IsLocalLevelAt D (replaceLocalLevel D K v φ_v L₂) v φ_v L₂ :=
  ⟨fun _ hg ↦ Subgroup.mem_sup_right ⟨_, hg, rfl⟩, (sup_le (fun x hx ↦ hL (hlev.2 x hx)) (by rintro _ ⟨g, hg, rfl⟩; change locProj D v φ_v (locEmb D v φ_v g) ∈ L₂; rwa [locProj_locEmb]) : replaceLocalLevel D K v φ_v L₂ ≤ L₂.comap (locProj D v φ_v))⟩
private lemma split_of_isLocalLevelAt (D : QuatAlg F) {K : Subgroup D.QuatAdelic} {v : New.FinPlace F} {φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {L : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D K v φ_v L) {k : D.QuatAdelic} (hk : k ∈ K) :
    ∃ k_off ∈ K, D.evalAt v k_off = 1 ∧ k = k_off * locEmb D v φ_v (locProj D v φ_v k) :=
  ⟨k * (locEmb D v φ_v (locProj D v φ_v k))⁻¹, mul_mem hk (inv_mem (hlev.1 _ (hlev.2 k hk))), by simp [locEmb, locProj, evalAt_singleQuatUnit_self]; ext1; simp, by group⟩
private lemma mem_replaceLocalLevel_split (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {L₁ L₂ : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D K v φ_v L₁) (hL : L₁ ≤ L₂) {u : D.QuatAdelic} (hu : u ∈ replaceLocalLevel D K v φ_v L₂) :
    ∃ k_off ∈ K, D.evalAt v k_off = 1 ∧ ∃ g ∈ L₂, u = k_off * locEmb D v φ_v g := by
  let P : Subgroup D.QuatAdelic :=
    { carrier := {x | ∃ k_off ∈ K, D.evalAt v k_off = 1 ∧ ∃ g ∈ L₂, x = k_off * locEmb D v φ_v g}, one_mem' := ⟨1, one_mem _, map_one _, 1, one_mem _, by simp⟩
      mul_mem' := by rintro _ _ ⟨k₁, hk₁, he₁, g₁, hg₁, rfl⟩ ⟨k₂, hk₂, he₂, g₂, hg₂, rfl⟩; refine ⟨k₁ * k₂, mul_mem hk₁ hk₂, by simp [he₁, he₂], g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩; rw [map_mul, ← mul_assoc, mul_assoc k₁, ← (commute_locEmb_of_evalAt_eq_one D φ_v he₂ g₁).eq]; group
      inv_mem' := by rintro _ ⟨k, hk, he, g, hg, rfl⟩; refine ⟨k⁻¹, inv_mem hk, by simp [he], g⁻¹, inv_mem hg, ?_⟩; rw [mul_inv_rev, ← map_inv, (commute_locEmb_of_evalAt_eq_one D φ_v (by simp [he]) g⁻¹).eq] }
  refine (sup_le (fun k hk ↦ ?_) (fun s hs ↦ ?_) : replaceLocalLevel D K v φ_v L₂ ≤ P) hu
  · obtain ⟨k_off, hk_off, hev, hk_eq⟩ := split_of_isLocalLevelAt D hlev hk; exact ⟨k_off, hk_off, hev, locProj D v φ_v k, hL (hlev.2 k hk), hk_eq⟩
  · obtain ⟨g, hg, rfl⟩ := hs; exact ⟨1, one_mem _, map_one _, g, hg, by change locEmb D v φ_v g = _; simp⟩
private lemma locInt_unit_of_val_eq_one {v : New.FinPlace F} (x : New.LocInt v) (hx : Valued.v (x : New.LocField v) = 1) : ∃ u : (New.LocInt v)ˣ, (u : New.LocInt v) = x :=
  have hx0 : (x : New.LocField v) ≠ 0 := fun h ↦ by simp [h] at hx
  ⟨⟨x, ⟨(x : New.LocField v)⁻¹, by rw [New.mem_LocInt, map_inv₀, hx, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
private lemma locInt_det_val_eq_one {v : New.FinPlace F} (M : GL (Fin 2) (New.LocInt v)) : Valued.v ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M).val.det) = 1 := by
  have hu : Valued.v (algebraMap (New.LocInt v) (New.LocField v) (M.det : (New.LocInt v)ˣ)) = 1 := le_antisymm (New.mem_LocInt.mp M.det.val.prop) (by
    have hm : Valued.v (algebraMap (New.LocInt v) (New.LocField v) (M.det : (New.LocInt v)ˣ)) * Valued.v (algebraMap (New.LocInt v) (New.LocField v) ((M.det⁻¹ : (New.LocInt v)ˣ) : New.LocInt v)) = 1 := by rw [← Valuation.map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
    by_contra hlt; push Not at hlt; exact absurd hm (mul_lt_one_of_lt_of_le hlt (New.mem_LocInt.mp M.det⁻¹.val.prop)).ne)
  simpa [Matrix.det_fin_two] using hu
private lemma gl2_mem_locMaxCompact_of_entries {v : New.FinPlace F} (g : GL (Fin 2) (New.LocField v)) (h00 : Valued.v (g.val 0 0) ≤ 1) (h01 : Valued.v (g.val 0 1) ≤ 1) (h10 : Valued.v (g.val 1 0) ≤ 1) (h11 : Valued.v (g.val 1 1) ≤ 1) (hdet : Valued.v g.val.det = 1) : g ∈ locMaxCompact v := by
  have hent : ∀ i j, Valued.v (g.val i j) ≤ 1 := fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption
  have hdet_inv : (g.val.det)⁻¹ ∈ New.LocInt v := New.mem_LocInt.mpr (by rw [map_inv₀, hdet, inv_one])
  have hinv_eq : (g⁻¹).val = (g.val.det)⁻¹ • g.val.adjugate := by
    have h1 : g.val * ((g.val.det)⁻¹ • g.val.adjugate) = 1 := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (fun h ↦ by simp [h] at hdet), one_smul]
    calc (g⁻¹).val = ((g⁻¹).val * g.val) * ((g.val.det)⁻¹ • g.val.adjugate) := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hinv_ent : ∀ i j, (g⁻¹).val i j ∈ New.LocInt v := fun i j ↦ by rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]; refine Subring.mul_mem _ hdet_inv ?_; rw [Matrix.adjugate_fin_two]; fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, hent]
  refine ⟨⟨Matrix.of fun i j ↦ ⟨g.val i j, New.mem_LocInt.mpr (hent i j)⟩, Matrix.of fun i j ↦ ⟨(g⁻¹).val i j, hinv_ent i j⟩,
    funext fun i ↦ funext fun j ↦ Subtype.ext <| by have hij := congrFun (congrFun (show g.val * (g⁻¹).val = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) i) j; rw [Matrix.mul_apply, Fin.sum_univ_two] at hij; fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij,
    funext fun i ↦ funext fun j ↦ Subtype.ext <| by have hij := congrFun (congrFun (show (g⁻¹).val * g.val = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i) j; rw [Matrix.mul_apply, Fin.sum_univ_two] at hij; fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij⟩, by ext i j; rfl⟩

private lemma val_lt_one_iff_le_exp_neg_one {v : New.FinPlace F} {x : New.LocField v} : Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | hne <;> [exact (by simp [h0]); exact (by rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]; omega)]
private def resLift (v : New.FinPlace F) (b : New.ResField v) : New.LocInt v := (IsLocalRing.residue_surjective b).choose
private lemma residue_resLift (v : New.FinPlace F) (b : New.ResField v) : IsLocalRing.residue (New.LocInt v) (resLift v b) = b := (IsLocalRing.residue_surjective b).choose_spec
private lemma val_sub_resLift_le {v : New.FinPlace F} (x : New.LocInt v) : Valued.v ((x : New.LocField v) - (resLift v (IsLocalRing.residue (New.LocInt v) x) : New.LocField v)) ≤ WithZero.exp (-1) :=
  val_lt_one_iff_le_exp_neg_one.mp (New.residue_eq_iff_valuation_sub_lt_one.mp (show IsLocalRing.residue (New.LocInt v) x = IsLocalRing.residue (New.LocInt v) (resLift v _) from (residue_resLift _ _).symm))

private def upperMat (v : New.FinPlace F) (b : New.ResField v) : GL (Fin 2) (New.LocInt v) := ⟨!![1, resLift v b; 0, 1], !![1, -resLift v b; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def uMat (v : New.FinPlace F) (b : New.ResField v) : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))
  ⟨!![resLift v b, 1; 1, 0], !![0, 1; 1, -resLift v b], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def w0Mat (v : New.FinPlace F) : GL (Fin 2) (New.LocInt v) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def wMat (v : New.FinPlace F) : GL (Fin 2) (New.LocField v) := ⟨!![0, 1; (New.uniformizer v : New.LocField v), 0], !![0, ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private def gamma0Rep (v : New.FinPlace F) (b : New.ResField v) : GL (Fin 2) (New.LocField v) := uMat v b * wMat v

private lemma uMat_inv (v : New.FinPlace F) (b : New.ResField v) : ((uMat v b)⁻¹).val = !![0, 1; 1, -(resLift v b : New.LocField v)] := by
  have h : !![0, (1 : New.LocField v); 1, -(resLift v b : New.LocField v)] * (uMat v b).val = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [uMat, Matrix.mul_apply, Fin.sum_univ_two]
  calc ((uMat v b)⁻¹).val = (!![0, 1; 1, -(resLift v b : New.LocField v)] * (uMat v b).val) * ((uMat v b)⁻¹).val := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
private lemma gamma0Rep_eq (v : New.FinPlace F) (b : New.ResField v) : gamma0Rep v b = Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) (upperMat v b) * TauCeti.diagGL ![New.uniformizer v, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0Rep, uMat, upperMat, wMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma gamma0Rep_inv (v : New.FinPlace F) (b : New.ResField v) : ((gamma0Rep v b)⁻¹).val = !![((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val, -((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val * (resLift v b : New.LocField v); 0, 1] := by
  have h : !![((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val, -((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val * (resLift v b : New.LocField v); 0, 1] * (gamma0Rep v b).val = 1 := by rw [gamma0Rep_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]
  calc ((gamma0Rep v b)⁻¹).val = (!![_, _; 0, 1] * (gamma0Rep v b).val) * ((gamma0Rep v b)⁻¹).val := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
private lemma wMat_mul_wMat (v : New.FinPlace F) : wMat v * wMat v = TauCeti.diagGL ![New.uniformizer v, New.uniformizer v] := by ext i j; fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma val_det_inv_mul {v : New.FinPlace F} (a b c : GL (Fin 2) (New.LocField v)) (hb : Valued.v b.val.det = 1) (hac : Valued.v a.val.det = Valued.v c.val.det) : Valued.v (a⁻¹ * (b * c)).val.det = 1 := by
  have ha_inv : (a⁻¹).val.det = (a.val.det)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
  have hc0 : c.val.det ≠ 0 := fun h ↦ by have := congrArg Matrix.det (show c.val * (c⁻¹).val = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]); rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this; exact zero_ne_one this
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, ha_inv, Valuation.map_mul, Valuation.map_mul, map_inv₀, hb, one_mul, hac, inv_mul_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr hc0)]

private lemma wMat_conj_mem_locGamma0 {v : New.FinPlace F} {g : GL (Fin 2) (New.LocField v)} (hg : g ∈ locGamma0 v 1) : (wMat v)⁻¹ * g * wMat v ∈ locGamma0 v 1 := by
  rcases hg with ⟨M, rfl, h10⟩; set gm := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M
  have hw0 : ((wMat v)⁻¹).val = !![0, ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val; 1, 0] := rfl; have hw1 : (wMat v).val = !![0, 1; (New.uniformizer v : New.LocField v), 0] := rfl
  have hval : ((wMat v)⁻¹ * gm * wMat v).val = !![gm.val 1 1, ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val * gm.val 1 0; gm.val 0 1 * (New.uniformizer v : New.LocField v), gm.val 0 0] := funext fun i ↦ funext fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Units.val_mul, hw0, hw1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; rw [mul_assoc, mul_comm (gm.val 1 1), ← mul_assoc, inv_mul_cancel₀ (New.uniformizer v).ne_zero, one_mul]
  have h01v : Valued.v (((wMat v)⁻¹ * gm * wMat v).val 0 1) ≤ 1 := by rw [hval]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]; exact (mul_le_mul_of_nonneg_left (by simpa [gm] using h10) zero_le).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
  have h10v : Valued.v (((wMat v)⁻¹ * gm * wMat v).val 1 0) ≤ WithZero.exp (-1) := by rw [hval]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Valuation.map_mul, New.v_uniformizer]; exact mul_le_of_le_one_left' (New.mem_LocInt.mp (M.val 0 1).prop)
  obtain ⟨M', hM'⟩ := gl2_mem_locMaxCompact_of_entries ((wMat v)⁻¹ * gm * wMat v) (by rw [hval]; exact New.mem_LocInt.mp (M.val 1 1).prop) h01v (h10v.trans (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))) (by rw [hval]; exact New.mem_LocInt.mp (M.val 0 0).prop) (by rw [mul_assoc]; exact val_det_inv_mul (wMat v) gm (wMat v) (locInt_det_val_eq_one M) rfl)
  exact ⟨M', hM', h10v⟩

private lemma locMaxCompact_left_cosets_locGamma0 (v : New.FinPlace F) :
    let rep : Option (New.ResField v) → GL (Fin 2) (New.LocField v) := fun o ↦ o.elim 1 (uMat v)
    (∀ i, rep i ∈ locMaxCompact v) ∧ (∀ g ∈ locMaxCompact v, ∃ i, (rep i : GL (Fin 2) (New.LocField v) ⧸ locGamma0 v 1) = g) ∧ Function.Injective fun i ↦ (rep i : GL (Fin 2) (New.LocField v) ⧸ locGamma0 v 1) := by
  intro rep; refine ⟨by rintro (_ | b); exact one_mem _; exact ⟨_, rfl⟩, ?_, ?_⟩
  · rintro g ⟨M, rfl⟩; set gm := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M
    by_cases hc : Valued.v (gm.val 1 0) ≤ WithZero.exp (-1)
    · exact ⟨none, QuotientGroup.eq.mpr (by simpa [rep] using ⟨M, rfl, hc⟩)⟩
    · have hc1 : Valued.v (gm.val 1 0) = 1 := le_antisymm (New.mem_LocInt.mp (M.val 1 0).prop) (by rw [← val_lt_one_iff_le_exp_neg_one] at hc; exact le_of_not_gt hc)
      obtain ⟨uc, huc⟩ := locInt_unit_of_val_eq_one (M.val 1 0) hc1; let b := IsLocalRing.residue (New.LocInt v) (M.val 0 0 * (uc⁻¹ : (New.LocInt v)ˣ).val)
      obtain ⟨Mu, hMu⟩ : uMat v b ∈ locMaxCompact v := ⟨_, rfl⟩; refine ⟨some b, QuotientGroup.eq.mpr ⟨Mu⁻¹ * M, by rw [map_mul, map_inv, hMu]; rfl, ?_⟩⟩
      change Valued.v (((uMat v b)⁻¹ * gm).val 1 0) ≤ WithZero.exp (-1)
      have h10 : ((uMat v b)⁻¹ * gm).val 1 0 = gm.val 0 0 - (resLift v b : New.LocField v) * gm.val 1 0 := by rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, uMat_inv]; simp; ring
      have hcu : (uc : New.LocField v) = gm.val 1 0 := by simpa [gm] using congrArg Subtype.val huc
      have hprod : gm.val 0 0 - (resLift v b : New.LocField v) * gm.val 1 0 = ((M.val 0 0 * (uc⁻¹ : (New.LocInt v)ˣ).val : New.LocInt v) - (resLift v b : New.LocField v)) * gm.val 1 0 := by change (M.val 0 0 : New.LocField v) - _ = _; rw [sub_mul, Subring.coe_mul, ← hcu, mul_assoc, ← Subring.coe_mul (New.LocInt v).toSubring (uc⁻¹ : (New.LocInt v)ˣ).val uc.val, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
      rw [h10, hprod, Valuation.map_mul, hc1, mul_one]; exact val_sub_resLift_le _
  · have hn : ∀ b, (rep none : GL (Fin 2) (New.LocField v) ⧸ locGamma0 v 1) ≠ rep (some b) := fun b h ↦ by rw [QuotientGroup.eq] at h; rcases h with ⟨_, _, h10⟩; have hv : ((rep none)⁻¹ * rep (some b)).val 1 0 = 1 := (by simp [rep, uMat]); rw [hv, map_one] at h10; exact absurd h10 (by simp [← WithZero.exp_zero, WithZero.exp_le_exp])
    rintro (_ | b₁) (_ | b₂) h <;> [rfl; exact absurd h (hn _); exact absurd h.symm (hn _); (
      rw [QuotientGroup.eq] at h; rcases h with ⟨_, _, h10⟩
      have hsub : ((rep (some b₁))⁻¹ * rep (some b₂)).val 1 0 = (resLift v b₂ : New.LocField v) - (resLift v b₁ : New.LocField v) := by change ((uMat v b₁)⁻¹ * uMat v b₂).val 1 0 = _; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, uMat_inv]; simp [uMat]; ring
      change Valued.v (((rep (some b₁))⁻¹ * rep (some b₂)).val 1 0) ≤ WithZero.exp (-1) at h10; rw [hsub, ← val_lt_one_iff_le_exp_neg_one] at h10
      exact congrArg some ((residue_resLift v b₁).symm.trans ((New.residue_eq_iff_valuation_sub_lt_one.mpr h10).symm.trans (residue_resLift v b₂))))]

private lemma exists_gamma0Rep_of_val11_eq_one {v : New.FinPlace F} (M₁ : GL (Fin 2) (New.LocInt v)) (hd1 : Valued.v ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₁).val 1 1) = 1) :
    let g₀ := TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]; let gm := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₁
    ∃ r, (gamma0Rep v r)⁻¹ * (gm * g₀) ∈ locMaxCompact v ∧ ((gamma0Rep v r)⁻¹ * (gm * g₀)).val 1 0 = gm.val 1 0 * (New.uniformizer v : New.LocField v) := by
  intro g₀ gm; obtain ⟨ud, hud⟩ := locInt_unit_of_val_eq_one (M₁.val 1 1) hd1; let r := IsLocalRing.residue (New.LocInt v) (M₁.val 0 1 * (ud⁻¹ : (New.LocInt v)ˣ).val)
  have hval : ((gamma0Rep v r)⁻¹ * (gm * g₀)).val = !![gm.val 0 0 - (resLift v r : New.LocField v) * gm.val 1 0, ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val * (gm.val 0 1 - (resLift v r : New.LocField v) * gm.val 1 1); gm.val 1 0 * (New.uniformizer v : New.LocField v), gm.val 1 1] := funext fun i ↦ funext fun j ↦ by
    have hgr := gamma0Rep_inv v r; fin_cases i <;> fin_cases j <;> simp [Units.val_mul, hgr, g₀, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val] <;> (field_simp [(New.uniformizer v).ne_zero]; ring)
  have hdu : (ud : New.LocField v) = gm.val 1 1 := by simpa [gm] using congrArg Subtype.val hud
  have h01v : Valued.v (((gamma0Rep v r)⁻¹ * (gm * g₀)).val 0 1) ≤ 1 := by
    rw [hval]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]
    have hsub : gm.val 0 1 - (resLift v r : New.LocField v) * gm.val 1 1 = ((M₁.val 0 1 * (ud⁻¹ : (New.LocInt v)ˣ).val : New.LocInt v) - (resLift v r : New.LocField v)) * gm.val 1 1 := by change (M₁.val 0 1 : New.LocField v) - _ = _; rw [sub_mul, Subring.coe_mul, ← hdu, mul_assoc, ← Subring.coe_mul (New.LocInt v).toSubring (ud⁻¹ : (New.LocInt v)ˣ).val ud.val, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
    rw [hsub, Valuation.map_mul, hd1, mul_one]; exact (mul_le_mul_of_nonneg_left (val_sub_resLift_le _) zero_le).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
  refine ⟨r, gl2_mem_locMaxCompact_of_entries _ (by rw [hval]; exact (Valuation.map_sub _ _ _).trans (max_le (New.mem_LocInt.mp (M₁.val 0 0).prop) (by rw [Valuation.map_mul]; exact mul_le_one' (New.mem_LocInt.mp (resLift v r).prop) (New.mem_LocInt.mp (M₁.val 1 0).prop))))
    h01v (by rw [hval]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Valuation.map_mul, New.v_uniformizer]; exact mul_le_one' (New.mem_LocInt.mp (M₁.val 1 0).prop) (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)))
    (by rw [hval]; exact hd1.le) (val_det_inv_mul _ gm g₀ (locInt_det_val_eq_one M₁) (by rw [gamma0Rep_eq]; simp [g₀, upperMat, Matrix.det_fin_two])), by rw [hval]; rfl⟩

private lemma gamma0Rep_inj_mod_maxCompact (v : New.FinPlace F) : Function.Injective fun b ↦ (gamma0Rep v b : GL (Fin 2) (New.LocField v) ⧸ locMaxCompact v) := by
  intro b₁ b₂ h; rw [QuotientGroup.eq] at h; rcases h with ⟨M, hM⟩; have h01 : Valued.v (((gamma0Rep v b₁)⁻¹ * gamma0Rep v b₂).val 0 1) ≤ 1 := by rw [← hM]; exact New.mem_LocInt.mp (M.val 0 1).prop
  have heq : ((gamma0Rep v b₁)⁻¹ * gamma0Rep v b₂).val 0 1 = ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val * ((resLift v b₂ : New.LocField v) - (resLift v b₁ : New.LocField v)) := by rw [Units.val_mul, gamma0Rep_inv, gamma0Rep_eq]; simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [heq, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg] at h01
  have hle : Valued.v ((resLift v b₂ : New.LocField v) - (resLift v b₁ : New.LocField v)) ≤ WithZero.exp (-1) := by simpa [← mul_assoc, ← WithZero.exp_add] using mul_le_mul_of_nonneg_left h01 (zero_le : 0 ≤ WithZero.exp (-1))
  exact (residue_resLift v b₁).symm.trans ((New.residue_eq_iff_valuation_sub_lt_one.mpr (val_lt_one_iff_le_exp_neg_one.mpr hle)).symm.trans (residue_resLift v b₂))

private lemma locMaxCompact_doubleCoset_diag (v : New.FinPlace F) :
    let g₀ := TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]; let rep : Option (New.ResField v) → GL (Fin 2) (New.LocField v) := fun o ↦ o.elim (wMat v) (gamma0Rep v)
    (∀ i, rep i ∈ doubleCoset g₀ (locMaxCompact v : Set (GL (Fin 2) (New.LocField v))) (locMaxCompact v)) ∧
    (∀ x ∈ doubleCoset g₀ (locMaxCompact v : Set (GL (Fin 2) (New.LocField v))) (locMaxCompact v), ∃ i, (rep i : GL (Fin 2) (New.LocField v) ⧸ locMaxCompact v) = x) ∧
    Function.Injective fun i ↦ (rep i : GL (Fin 2) (New.LocField v) ⧸ locMaxCompact v) := by
  intro g₀ rep; refine ⟨?_, ?_, ?_⟩
  · rintro (_ | b)
    · refine mem_doubleCoset.mpr ⟨_, ⟨w0Mat v, rfl⟩, 1, one_mem _, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [rep, g₀, w0Mat, wMat, Matrix.mul_apply, Fin.sum_univ_two]
    · exact mem_doubleCoset.mpr ⟨_, ⟨upperMat v b, rfl⟩, 1, one_mem _, by change gamma0Rep v b = _; rw [gamma0Rep_eq]; simp [g₀]⟩
  · rintro x hx; obtain ⟨k₁, ⟨M₁, rfl⟩, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx; set gm := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₁
    by_cases hd1 : Valued.v (gm.val 1 1) = 1
    · obtain ⟨r, hr, _⟩ := exists_gamma0Rep_of_val11_eq_one M₁ hd1
      exact ⟨some r, QuotientGroup.eq.mpr (by change (gamma0Rep v r)⁻¹ * (gm * g₀ * k₂) ∈ locMaxCompact v; rw [show (gamma0Rep v r)⁻¹ * (gm * g₀ * k₂) = ((gamma0Rep v r)⁻¹ * (gm * g₀)) * k₂ by group]; exact mul_mem hr hk₂)⟩
    · have hdlt : Valued.v (gm.val 1 1) ≤ WithZero.exp (-1) := val_lt_one_iff_le_exp_neg_one.mp (lt_of_le_of_ne (New.mem_LocInt.mp (M₁.val 1 1).prop) hd1); have hw0 : ((wMat v)⁻¹).val = !![0, ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val; 1, 0] := rfl
      have hval : ((wMat v)⁻¹ * (gm * g₀)).val = !![gm.val 1 0, ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val * gm.val 1 1; gm.val 0 0 * (New.uniformizer v : New.LocField v), gm.val 0 1] := funext fun i ↦ funext fun j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Units.val_mul, hw0, g₀, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val]; field_simp [(New.uniformizer v).ne_zero]
      have hw_mem : (wMat v)⁻¹ * (gm * g₀) ∈ locMaxCompact v := gl2_mem_locMaxCompact_of_entries _ (by rw [hval]; exact New.mem_LocInt.mp (M₁.val 1 0).prop)
        (by rw [hval]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]; exact (mul_le_mul_of_nonneg_left hdlt zero_le).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]))
        (by rw [hval]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Valuation.map_mul, New.v_uniformizer]; exact mul_le_one' (New.mem_LocInt.mp (M₁.val 0 0).prop) (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)))
        (by rw [hval]; exact New.mem_LocInt.mp (M₁.val 0 1).prop) (val_det_inv_mul _ gm g₀ (locInt_det_val_eq_one M₁) (by simp [wMat, g₀, Matrix.det_fin_two]))
      exact ⟨none, QuotientGroup.eq.mpr (by change (wMat v)⁻¹ * (gm * g₀ * k₂) ∈ locMaxCompact v; rw [show (wMat v)⁻¹ * (gm * g₀ * k₂) = ((wMat v)⁻¹ * (gm * g₀)) * k₂ by group]; exact mul_mem hw_mem hk₂)⟩
  · have hnw : ∀ b, (rep none : GL (Fin 2) (New.LocField v) ⧸ locMaxCompact v) ≠ rep (some b) := fun b h ↦ by
      rw [QuotientGroup.eq] at h; rcases h with ⟨M, hM⟩; have h01 : Valued.v (((wMat v)⁻¹ * gamma0Rep v b).val 0 1) ≤ 1 := by change Valued.v (((rep none)⁻¹ * rep (some b)).val 0 1) ≤ 1; rw [← hM]; exact New.mem_LocInt.mp (M.val 0 1).prop
      have hv : ((wMat v)⁻¹ * gamma0Rep v b).val 0 1 = ((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val := by rw [Units.val_mul, gamma0Rep_eq]; simp [wMat, upperMat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hv, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg] at h01; exact absurd h01 (by simp [← WithZero.exp_zero, WithZero.exp_le_exp])
    rintro (_ | b₁) (_ | b₂) h; all_goals first | rfl | exact absurd h (hnw _) | exact absurd h.symm (hnw _) | exact congrArg some (gamma0Rep_inj_mod_maxCompact v h)

private lemma locGamma0_doubleCoset_diag (v : New.FinPlace F) :
    let g₀ := TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]
    (∀ b, gamma0Rep v b ∈ doubleCoset g₀ (locGamma0 v 1 : Set (GL (Fin 2) (New.LocField v))) (locGamma0 v 1)) ∧
    (∀ x ∈ doubleCoset g₀ (locGamma0 v 1 : Set (GL (Fin 2) (New.LocField v))) (locGamma0 v 1), ∃ b, (gamma0Rep v b : GL (Fin 2) (New.LocField v) ⧸ locGamma0 v 1) = x) ∧
    Function.Injective fun b ↦ (gamma0Rep v b : GL (Fin 2) (New.LocField v) ⧸ locGamma0 v 1) := by
  intro g₀; refine ⟨fun b ↦ mem_doubleCoset.mpr ⟨_, ⟨upperMat v b, rfl, by simp [upperMat]⟩, 1, one_mem _, by rw [gamma0Rep_eq]; simp [g₀]⟩, ?_, fun b₁ b₂ h ↦ gamma0Rep_inj_mod_maxCompact v (QuotientGroup.eq.mpr (let ⟨M, hM, _⟩ := QuotientGroup.eq.mp h; ⟨M, hM⟩))⟩
  rintro x hx; obtain ⟨k₁, ⟨M₁, rfl, hM₁10⟩, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx; set gm := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₁
  have hlt10 : Valued.v (gm.val 1 0) < 1 := val_lt_one_iff_le_exp_neg_one.mpr hM₁10
  have h0110 : Valued.v (gm.val 0 1 * gm.val 1 0) < Valued.v gm.val.det := by rw [locInt_det_val_eq_one M₁, Valuation.map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hlt10 (New.mem_LocInt.mp (M₁.val 0 1).prop)
  have hprod : Valued.v (gm.val 0 0 * gm.val 1 1) = 1 := by rw [show gm.val 0 0 * gm.val 1 1 = gm.val.det + gm.val 0 1 * gm.val 1 0 by rw [Matrix.det_fin_two]; ring, Valuation.map_add_eq_of_lt_left Valued.v h0110, locInt_det_val_eq_one M₁]
  have hd1 : Valued.v (gm.val 1 1) = 1 := le_antisymm (New.mem_LocInt.mp (M₁.val 1 1).prop) (by by_contra hlt; push Not at hlt; exact absurd (hprod ▸ (by rw [Valuation.map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hlt (New.mem_LocInt.mp (M₁.val 0 0).prop) : Valued.v (gm.val 0 0 * gm.val 1 1) < 1)) (lt_irrefl 1))
  obtain ⟨r, ⟨M', hM'⟩, h10⟩ := exists_gamma0Rep_of_val11_eq_one M₁ hd1; refine ⟨r, QuotientGroup.eq.mpr ?_⟩; rw [show (gamma0Rep v r)⁻¹ * (gm * g₀ * k₂) = ((gamma0Rep v r)⁻¹ * (gm * g₀)) * k₂ by group]
  exact mul_mem ⟨M', hM', by change Valued.v (((gamma0Rep v r)⁻¹ * (gm * g₀)).val 1 0) ≤ WithZero.exp (-1); rw [h10, Valuation.map_mul, New.v_uniformizer]; exact mul_le_of_le_one_left' hlt10.le⟩ hk₂

private lemma quatHeckeOp_local_eq_sum {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F} {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u) {g_loc : GL (Fin 2) (New.LocField u)} {ι : Type*} [Fintype ι] {a_loc : ι → GL (Fin 2) (New.LocField u)}
    (hmem : ∀ i, a_loc i ∈ doubleCoset g_loc (L_u : Set (GL (Fin 2) (New.LocField u))) L_u) (hcover : ∀ x ∈ doubleCoset g_loc (L_u : Set (GL (Fin 2) (New.LocField u))) L_u, ∃ i, (a_loc i : GL (Fin 2) (New.LocField u) ⧸ L_u) = x)
    (hinj : Function.Injective fun i ↦ (a_loc i : GL (Fin 2) (New.LocField u) ⧸ L_u)) {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V} (hf : ∀ w ∈ K, ∀ x : D.QuatAdelic, f (x * w) = f x) :
    quatHeckeOp (locEmb D u φ_u g_loc) K f = ∑ i : ι, quatRightTranslate (locEmb D u φ_u (a_loc i)) f := by
  classical
  let g := locEmb D u φ_u g_loc; let a : ι → D.QuatAdelic := fun i ↦ locEmb D u φ_u (a_loc i)
  have hmem_gl : ∀ i, a i ∈ doubleCoset g (K : Set D.QuatAdelic) K := fun i ↦ by obtain ⟨l₁, hl₁, l₂, hl₂, heq⟩ := mem_doubleCoset.mp (hmem i); exact mem_doubleCoset.mpr ⟨locEmb D u φ_u l₁, hlev.1 _ hl₁, locEmb D u φ_u l₂, hlev.1 _ hl₂, by simp [a, g, ← map_mul, heq]⟩
  have hcover_gl : ∀ x ∈ doubleCoset g (K : Set D.QuatAdelic) K, ∃ i, (a i : D.QuatAdelic ⧸ K) = x := by
    rintro x hx; obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx; obtain ⟨k_off, hk_off, hev_off, hk₁_eq⟩ := split_of_isLocalLevelAt D hlev hk₁
    obtain ⟨i, hi⟩ := hcover _ (mem_doubleCoset.mpr ⟨locProj D u φ_u k₁, hlev.2 k₁ hk₁, 1, one_mem _, (mul_one _).symm⟩); refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    have hk_eq' : k₁ * g * k₂ = locEmb D u φ_u (locProj D u φ_u k₁ * g_loc) * (k_off * k₂) := by conv_lhs => rw [hk₁_eq]; change k_off * locEmb D u φ_u (locProj D u φ_u k₁) * locEmb D u φ_u g_loc * k₂; rw [mul_assoc k_off, ← map_mul, (commute_locEmb_of_evalAt_eq_one D φ_u hev_off _).eq, mul_assoc]
    rw [hk_eq', show (a i)⁻¹ * (locEmb D u φ_u (locProj D u φ_u k₁ * g_loc) * (k_off * k₂)) = locEmb D u φ_u ((a_loc i)⁻¹ * (locProj D u φ_u k₁ * g_loc)) * (k_off * k₂) by simp [a, map_mul, map_inv, mul_assoc]]
    exact mul_mem (hlev.1 _ (QuotientGroup.eq.mp hi)) (mul_mem hk_off hk₂)
  have hinj_gl : Function.Injective fun i ↦ (a i : D.QuatAdelic ⧸ K) := fun i₁ i₂ h ↦ by have hloc := hlev.2 _ (QuotientGroup.eq.mp h); change locProj D u φ_u ((locEmb D u φ_u (a_loc i₁))⁻¹ * locEmb D u φ_u (a_loc i₂)) ∈ L_u at hloc; rw [map_mul, map_inv, locProj_locEmb, locProj_locEmb] at hloc; exact hinj (QuotientGroup.eq.mpr hloc)
  let img := Set.range fun i : ι ↦ (a i : D.QuatAdelic ⧸ K); have : Finite img := (Set.finite_range _).to_subtype
  have hfin : Finite (DecompQuotient K K g) := Finite.of_injective (fun v : DecompQuotient K K g ↦ (⟨((v.out : D.QuatAdelic) * g : D.QuatAdelic ⧸ K), hcover_gl _ (mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, (mul_one _).symm⟩)⟩ : img)) fun v₁ v₂ h ↦ mk_out_mul_injective K K g (congrArg Subtype.val h)
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have hmatch : ∀ v : DecompQuotient K K g, ∃ i : ι, (a i : D.QuatAdelic ⧸ K) = ((v.out : D.QuatAdelic) * g) := fun v ↦ hcover_gl _ (mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, (mul_one _).symm⟩)
  choose φ hφ using hmatch; have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ mk_out_mul_injective K K g ((hφ v₁).symm.trans ((congrArg (fun i ↦ (a i : _ ⧸ K)) h).trans (hφ v₂)))
  have hφ_surj : Function.Surjective φ := fun i ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := mem_doubleCoset.mp (hmem_gl i); let v : DecompQuotient K K g := QuotientGroup.mk ⟨k₁, hk₁⟩; obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁, hk₁⟩
    have hout : (v.out : D.QuatAdelic) = k₁ * n := by simpa [v, Subgroup.coe_mul] using congrArg Subtype.val hn
    have hq : ((v.out : D.QuatAdelic) * g : D.QuatAdelic ⧸ K) = a i := by rw [QuotientGroup.eq, heq, hout, show (k₁ * (n : D.QuatAdelic) * g)⁻¹ * (k₁ * g * k₂) = (g⁻¹ * (n : D.QuatAdelic) * g)⁻¹ * k₂ by group]; exact K.mul_mem (K.inv_mem (conj_mem_of_stabilizer g n)) hk₂
    exact ⟨v, hinj_gl ((hφ v).trans hq)⟩
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply]; refine Fintype.sum_bijective φ ⟨hφ_inj, hφ_surj⟩ _ _ fun v ↦ ?_
  have hu : ((a (φ v))⁻¹ * ((v.out : D.QuatAdelic) * g)) ∈ K := QuotientGroup.eq.mp (hφ v); ext1 x; change f (x * (v.out * g)) = f (x * a (φ v))
  rw [show x * ((v.out : D.QuatAdelic) * g) = (x * a (φ v)) * ((a (φ v))⁻¹ * ((v.out : D.QuatAdelic) * g)) by group, hf _ hu]

private lemma spherical_lift_ne_zero [NumberField.IsTotallyReal F] {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι) {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (Q : QuatOrdinaryData ℓ F k O' ι v) (hsq : (ι Q.α_v) ^ 2 = (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ)) : False := by
  have : New.ThePrime ℓ := ⟨⟩; obtain ⟨j, -, -⟩ := Lib.HilbertGalois.Rational.exists_padicIso_compatible_aux ι hι (S := ∅) Set.countable_empty; obtain ⟨c, hc⟩ := Q.ω_unif_val_O'
  have hO' : Q.α_v ^ 2 = (c : O') * (v.q : O') ^ (k - 2) := hι (by rw [map_pow, map_mul, map_pow, map_natCast, hsq, hc])
  have hu : ‖j (Q.α_v ^ 2)‖ = 1 := by
    obtain ⟨u, hu_eq⟩ := Q.α_v_unit; rw [← hu_eq]; have h1 := Lib.HilbertGalois.Rational.padicAlgHom_norm_le_one j (u : O'); have h2 := Lib.HilbertGalois.Rational.padicAlgHom_norm_le_one j ((u⁻¹ : O'ˣ) : O')
    have hm : ‖j (u : O')‖ * ‖j ((u⁻¹ : O'ˣ) : O')‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
    have hu1 : ‖j (u : O')‖ = 1 := (by nlinarith [norm_nonneg (j (u : O')), norm_nonneg (j ((u⁻¹ : O'ˣ) : O'))]); simp [map_pow, norm_pow, hu1]
  have hdvd : ℓ ∣ v.q := by
    have h1 : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {(ℓ : 𝓞 F)}) := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    rw [Ideal.absNorm_span_singleton, show (ℓ : 𝓞 F) = algebraMap ℤ (𝓞 F) (ℓ : ℤ) by simp, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast] at h1
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Fact.out).mp h1; cases m with | zero => exact absurd hm (by simp [v.one_lt_q.ne']) | succ m => exact ⟨ℓ ^ m, by simpa [New.FinPlace.q, pow_succ'] using hm⟩
  obtain ⟨q', hq'⟩ := hdvd
  have hq_norm : ‖j (v.q : O')‖ ≤ (ℓ : ℝ)⁻¹ := by rw [hq', Nat.cast_mul, map_mul, map_natCast, map_natCast, norm_mul, New.norm_p_eq_inv]; exact mul_le_of_le_one_right (by positivity) (by simpa using Lib.HilbertGalois.Rational.padicAlgHom_norm_le_one j (q' : O'))
  have hlt : ‖j ((c : O') * (v.q : O') ^ (k - 2))‖ < 1 := by rw [map_mul, map_pow, norm_mul, norm_pow]; exact (mul_le_mul (Lib.HilbertGalois.Rational.padicAlgHom_norm_le_one j (c : O')) (pow_le_pow_left₀ (norm_nonneg _) hq_norm _) (by positivity) (by positivity)).trans_lt (by rw [one_mul]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)) (by omega))
  rw [← hO', hu] at hlt; exact lt_irrefl 1 hlt

variable [NumberField.IsTotallyReal F]

/-- **Spherical lift at an unramified ordinary place `v ∣ ℓ`**: when `localUnitChar Q.ω v = 1`,
`f_sph := (1 + T_w) Q.f_D` is a nonzero `GL₂(𝓞_v)`-spherical eigenform at `v` (same eigenvalues off
`Q.S`, and `T_v`-eigenvalue `ι Q.α_v + v.q * ω(ϖ_v) / ι Q.α_v`). Nonvanishing uses `3 ≤ k` and
`IsUnit Q.α_v` to rule out `α_v² = ω(ϖ_v)`. -/
theorem spherical_lift_of_iwahori_ordinary {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (Q : QuatOrdinaryData ℓ F k O' ι v) (hω_unram : localUnitChar Q.ω v = 1) :
    let K_sph := replaceLocalLevel Q.D Q.K v (Q.φ v) (locMaxCompact v)
    ∃ f_sph : DefiniteQuatFn Q.D (QuatWeight.parallel k),
      IsOpen (K_sph : Set Q.D.QuatAdelic) ∧
      K_sph ≤ Q.D.adelicOrderUnits Q.𝒪 ∧
      (∀ w : New.FinPlace F, w ∉ Q.S ∨ w = v → IsMaximalCompactAt Q.D K_sph w (Q.φ w)) ∧
      f_sph ∈ DefiniteQuatFormsChar Q.D k K_sph Q.ω ∧
      f_sph ≠ 0 ∧
      (∀ w : New.FinPlace F, w ∉ Q.S →
        quatHeckeT Q.D w (Q.φ w) K_sph f_sph = Q.a_T w • f_sph) ∧
      (∀ w : New.FinPlace F, w ∉ Q.S →
        quatRightTranslate
          (Q.D.diagAtPlace w (Q.φ w) (New.uniformizer w) (New.uniformizer w)) f_sph =
          Q.a_S w • f_sph) ∧
      quatHeckeT Q.D v (Q.φ v) K_sph f_sph =
        (ι Q.α_v + (v.q : ℂ) * (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) / ι Q.α_v) • f_sph ∧
      quatRightTranslate
        (Q.D.diagAtPlace v (Q.φ v) (New.uniformizer v) (New.uniformizer v)) f_sph =
        (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) • f_sph := by
  intro K_sph; let : Fintype (New.ResField v) := Fintype.ofFinite _; obtain ⟨hlev₀, hf₀_mem, hU₀⟩ := gamma0_invariance_of_unramified_centralChar Q hω_unram
  have hα_ne : ι Q.α_v ≠ 0 := (Q.α_v_unit.map ι).ne_zero
  obtain ⟨hlev₁, hf₁_forms, hU₁⟩ := level_lower_gamma0_of_heckeU Q.D k v (Q.φ v) (replaceLocalLevel Q.D Q.K v (Q.φ v) (locGamma0 v Q.r_v)) Q.r_v Q.r_v_pos hlev₀ Q.f_D hf₀_mem.1 (ι Q.α_v) hα_ne hU₀
  set K₁ := replaceLocalLevel Q.D (replaceLocalLevel Q.D Q.K v (Q.φ v) (locGamma0 v Q.r_v)) v (Q.φ v) (locGamma0 v 1)
  have hk1_max : locK1 v Q.r_v ≤ locMaxCompact v := fun _ h ↦ ⟨h.1.choose, h.1.choose_spec.1⟩
  have hlev_sph : IsLocalLevelAt Q.D K_sph v (Q.φ v) (locMaxCompact v) := isLocalLevelAt_replaceLocalLevel Q.D Q.K v (Q.φ v) Q.level_at_v hk1_max
  set W := locEmb Q.D v (Q.φ v) (wMat v); set α : ℂ := ι Q.α_v; set ω_v : ℂ := (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ); set f_sph : DefiniteQuatFn Q.D (QuatWeight.parallel k) := quatRightTranslate W Q.f_D + α • Q.f_D
  have hW_sq : W * W = Q.D.scalarAdelic (New.locIdele v (New.uniformizer v)) := by rw [← (Lib.HilbertGalois.Carayol.diagAtPlace_uniformizer_eq_scalarAdelic Q.D v (Q.φ v)).1]; simp [W, locEmb, QuatAlg.diagAtPlace, ← map_mul, wMat_mul_wMat]
  have hRW_sq : quatRightTranslate W (quatRightTranslate W Q.f_D) = ω_v • Q.f_D := by ext g idx; simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]; rw [hW_sq, Q.f_D_mem.2]; rfl
  have hU_sum : ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (gamma0Rep v b)) Q.f_D = α • Q.f_D := by
    have h := quatHeckeOp_local_eq_sum hlev₁ (locGamma0_doubleCoset_diag v).1 (locGamma0_doubleCoset_diag v).2.1 (locGamma0_doubleCoset_diag v).2.2 (fun u hu g ↦ hf₁_forms.2.2 u hu g)
    change quatHeckeU Q.D v (Q.φ v) K₁ Q.f_D = _ at h; rw [← h, hU₁]
  have hf_K1_inv : ∀ u ∈ K₁, ∀ g : Q.D.QuatAdelic, quatRightTranslate W Q.f_D (g * u) = quatRightTranslate W Q.f_D g := by
    intro u hu g; obtain ⟨u_off, hu_off, hev_off, hu_eq⟩ := split_of_isLocalLevelAt Q.D hlev₁ hu; have hc := (commute_locEmb_of_evalAt_eq_one Q.D (Q.φ v) hev_off (wMat v)).eq
    have hconj_eq : W⁻¹ * u * W = u_off * locEmb Q.D v (Q.φ v) ((wMat v)⁻¹ * locProj Q.D v (Q.φ v) u * wMat v) := by
      conv_lhs => rw [hu_eq]
      rw [← mul_assoc W⁻¹ u_off, show W⁻¹ * u_off = u_off * W⁻¹ by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc, mul_assoc, mul_inv_cancel, mul_one], mul_assoc u_off W⁻¹, mul_assoc u_off]
      dsimp only [W]; rw [← map_inv (locEmb Q.D v (Q.φ v)), ← map_mul (locEmb Q.D v (Q.φ v)), ← map_mul (locEmb Q.D v (Q.φ v))]
    have hconj : W⁻¹ * u * W ∈ K₁ := hconj_eq ▸ mul_mem hu_off (hlev₁.1 _ (wMat_conj_mem_locGamma0 (hlev₁.2 u hu)))
    change Q.f_D (g * u * W) = Q.f_D (g * W); rw [show g * u * W = (g * W) * (W⁻¹ * u * W) by group, hf₁_forms.2.2 _ hconj]
  have hf_sph_char : f_sph ∈ DefiniteQuatFormsChar Q.D k K_sph Q.ω := by
    have h_sum : f_sph = ∑ i : Option (New.ResField v), quatRightTranslate (locEmb Q.D v (Q.φ v) (i.elim 1 (uMat v))) (quatRightTranslate W Q.f_D) := by
      dsimp only [f_sph]; rw [Fintype.sum_option]; dsimp only [Option.elim_none, Option.elim_some]; rw [map_one]
      have h1 : quatRightTranslate (1 : Q.D.QuatAdelic) (quatRightTranslate W Q.f_D) = quatRightTranslate W Q.f_D := by ext g idx; simp [quatRightTranslate]
      rw [h1, ← hU_sum]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_; ext g idx; simp [W, quatRightTranslate, gamma0Rep, locEmb, mul_assoc]
    refine ⟨⟨?_, ?_, fun u hu g ↦ ?_⟩, fun z g ↦ ?_⟩
    · exact (Q.f_D_mem.1.1.comp_continuous ((continuous_mul_quatAdelic Q.D).comp (continuous_id.prodMk continuous_const))).add (Q.f_D_mem.1.1.comp (α • ·))
    · intro γ g; change quatRightTranslate W Q.f_D (Q.D.diagEmb γ * g) + α • Q.f_D (Q.D.diagEmb γ * g) = (Q.D.weightRep (QuatWeight.parallel k) γ) (quatRightTranslate W Q.f_D g + α • Q.f_D g)
      rw [map_add, map_smul, show quatRightTranslate W Q.f_D (Q.D.diagEmb γ * g) = (Q.D.weightRep (QuatWeight.parallel k) γ) (quatRightTranslate W Q.f_D g) by simpa [quatRightTranslate, mul_assoc] using Q.f_D_mem.1.2.1 γ (g * W), Q.f_D_mem.1.2.1 γ g]
    · obtain ⟨k_off, hk_off, hev_off, g_loc, hg_loc, hk_eq⟩ := mem_replaceLocalLevel_split Q.D Q.K v (Q.φ v) Q.level_at_v hk1_max hu
      let rep : Option (New.ResField v) → GL (Fin 2) (New.LocField v) := fun o ↦ o.elim 1 (uMat v); have hcos := locMaxCompact_left_cosets_locGamma0 v
      let perm : Option (New.ResField v) → Option (New.ResField v) := fun i ↦ (hcos.2.1 (g_loc * rep i) (mul_mem hg_loc (hcos.1 i))).choose
      have hperm_spec : ∀ i, (rep (perm i) : GL (Fin 2) (New.LocField v) ⧸ locGamma0 v 1) = g_loc * rep i := fun i ↦ (hcos.2.1 (g_loc * rep i) (mul_mem hg_loc (hcos.1 i))).choose_spec
      have hperm_inj : Function.Injective perm := fun i₁ i₂ hi ↦ by have h1 : ((g_loc * rep i₁ : GL (Fin 2) (New.LocField v)) : _ ⧸ locGamma0 v 1) = (g_loc * rep i₂) := (hperm_spec i₁).symm.trans (by rw [hi, hperm_spec i₂]); rw [QuotientGroup.eq] at h1; exact hcos.2.2 (QuotientGroup.eq.mpr (by simpa [mul_assoc] using h1))
      change f_sph (g * u) = f_sph g; rw [h_sum, Finset.sum_apply, Finset.sum_apply]; refine Fintype.sum_bijective perm ((Finite.injective_iff_bijective).mp hperm_inj) _ _ fun i ↦ ?_
      have hgam : (rep (perm i))⁻¹ * (g_loc * rep i) ∈ locGamma0 v 1 := QuotientGroup.eq.mp (hperm_spec i)
      have hu_mul : u * locEmb Q.D v (Q.φ v) (rep i) = locEmb Q.D v (Q.φ v) (rep (perm i)) * (locEmb Q.D v (Q.φ v) ((rep (perm i))⁻¹ * (g_loc * rep i)) * k_off) := by rw [hk_eq, mul_assoc k_off, ← map_mul, (commute_locEmb_of_evalAt_eq_one Q.D (Q.φ v) hev_off (g_loc * rep i)).eq, map_mul, map_mul, map_inv, ← map_mul]; group
      dsimp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]; rw [mul_assoc g u, show locEmb Q.D v (Q.φ v) (i.elim 1 (uMat v)) = locEmb Q.D v (Q.φ v) (rep i) from rfl, hu_mul, ← mul_assoc g]
      exact hf_K1_inv _ (mul_mem (hlev₁.1 _ hgam) (Subgroup.mem_sup_left (Subgroup.mem_sup_left hk_off))) (g * locEmb Q.D v (Q.φ v) (rep (perm i)))
    · have hcomm : W * Q.D.scalarAdelic z = Q.D.scalarAdelic z * W := Units.ext (by rw [Units.val_mul, Units.val_mul]; exact (Algebra.commutes _ _).symm)
      dsimp only [f_sph, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]; rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, mul_assoc g, ← hcomm, ← mul_assoc g, Q.f_D_mem.2 z (g * W), Q.f_D_mem.2 z g, smul_add, smul_comm α]
  have hmax_ne : ∀ {w : New.FinPlace F}, w ∉ Q.S → IsLocalLevelAt Q.D K_sph w (Q.φ w) (locMaxCompact w) := fun {w} hw ↦ by
    have hwv : w ≠ v := fun h ↦ hw (by subst h; exact Q.v_mem_S)
    exact ⟨fun _ ⟨g, hg⟩ ↦ hg ▸ Subgroup.mem_sup_left ((Q.maxCompact_off w hw).1 g), (sup_le (fun x hx ↦ (Q.maxCompact_off w hw).2 x hx) (by rintro x ⟨g, _, rfl⟩; change locProj Q.D w (Q.φ w) (Q.D.singleQuatUnit v _) ∈ locMaxCompact w; rw [locProj, MonoidHom.comp_apply, evalAt_singleQuatUnit_ne Q.D hwv, map_one]; exact one_mem _) : K_sph ≤ (locMaxCompact w).comap (locProj Q.D w (Q.φ w)))⟩
  refine ⟨f_sph, isOpen_of_le_open le_sup_left Q.K_open, ?_, ?_, hf_sph_char, ?_, ?_, ?_, ?_, ?_⟩
  · refine sup_le Q.K_le ?_; rintro _ ⟨_, ⟨M, rfl⟩, rfl⟩ w; by_cases hw : w = v
    · subst hw; dsimp only [MonoidHom.comp_apply]
      exact ⟨(Q.localOrder_at_v _).mpr ⟨M.val, by rw [evalAt_singleQuatUnit_self]; simp⟩, (Q.localOrder_at_v _).mpr ⟨(M⁻¹ : GL (Fin 2) (New.LocInt w)).val, congrArg (fun x : GL (Fin 2) (New.LocField w) ↦ x.val) (show locProj Q.D w (Q.φ w) (locEmb Q.D w (Q.φ w) (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M))⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M⁻¹ by rw [map_inv, locProj_locEmb, ← map_inv]).symm⟩⟩
    · simp [evalAt_singleQuatUnit_ne Q.D hw]
  · rintro w (hw | rfl) <;> [exact ⟨fun g ↦ (hmax_ne hw).1 _ ⟨g, rfl⟩, (hmax_ne hw).2⟩; exact ⟨fun g ↦ hlev_sph.1 _ ⟨g, rfl⟩, fun k hk ↦ hlev_sph.2 k hk⟩]
  · intro h0; have hW0 : quatRightTranslate W Q.f_D = (-α) • Q.f_D := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    have hsq : α ^ 2 • Q.f_D = ω_v • Q.f_D := by have h1 := congrArg (quatRightTranslate W) hW0; rw [hRW_sq, map_smul, hW0, smul_smul] at h1; simpa [pow_two, neg_mul_neg] using h1.symm
    obtain ⟨g, hg⟩ := Function.ne_iff.mp Q.f_D_ne; exact spherical_lift_ne_zero hk3 hι hv Q (smul_left_injective ℂ hg (by simpa using congrFun hsq g))
  · intro w hw; let : Fintype (New.ResField w) := Fintype.ofFinite _; have hwv : w ≠ v := fun h ↦ hw (h ▸ Q.v_mem_S)
    have hmax_K : IsLocalLevelAt Q.D Q.K w (Q.φ w) (locMaxCompact w) := ⟨by rintro _ ⟨g, rfl⟩; exact (Q.maxCompact_off w hw).1 g, fun k hk ↦ (Q.maxCompact_off w hw).2 k hk⟩
    have h1 := quatHeckeOp_local_eq_sum (hmax_ne hw) (locMaxCompact_doubleCoset_diag w).1 (locMaxCompact_doubleCoset_diag w).2.1 (locMaxCompact_doubleCoset_diag w).2.2 hf_sph_char.1.2.2
    have h2 := quatHeckeOp_local_eq_sum hmax_K (locMaxCompact_doubleCoset_diag w).1 (locMaxCompact_doubleCoset_diag w).2.1 (locMaxCompact_doubleCoset_diag w).2.2 Q.f_D_mem.1.2.2
    change quatHeckeT Q.D w (Q.φ w) K_sph f_sph = _ at h1; change quatHeckeT Q.D w (Q.φ w) Q.K Q.f_D = _ at h2; rw [Q.heckeT_off w hw] at h2
    have hcomm_sum : ∑ i : Option (New.ResField w), quatRightTranslate (locEmb Q.D w (Q.φ w) (i.elim (wMat w) (gamma0Rep w))) (quatRightTranslate W Q.f_D) =
        quatRightTranslate W (∑ i : Option (New.ResField w), quatRightTranslate (locEmb Q.D w (Q.φ w) (i.elim (wMat w) (gamma0Rep w))) Q.f_D) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; have hc : Commute (locEmb Q.D w (Q.φ w) (i.elim (wMat w) (gamma0Rep w))) W := eq_of_forall_evalAt Q.D fun u ↦ by by_cases hu : u = w <;> simp [W, locEmb, evalAt_singleQuatUnit_ne, hu, hwv]
      ext g idx; simp [quatRightTranslate, mul_assoc, hc.eq]
    rw [h1]; dsimp only [f_sph]; simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; rw [hcomm_sum, ← h2, map_smul, smul_add, smul_comm α]
  · intro w hw; have hc := (Lib.HilbertGalois.Carayol.diagAtPlace_diag_comm Q.D w (Q.φ w) (New.uniformizer w) W).eq
    have hs : quatRightTranslate (Q.D.diagAtPlace w (Q.φ w) (New.uniformizer w) (New.uniformizer w)) (quatRightTranslate W Q.f_D) = quatRightTranslate W (Q.a_S w • Q.f_D) := by rw [← Q.heckeS_off w hw]; ext g idx; simp [quatRightTranslate, mul_assoc, hc]
    rw [map_add, map_smul, hs, Q.heckeS_off w hw, map_smul, smul_add, smul_comm α]
  · have hT := quatHeckeOp_local_eq_sum hlev_sph (locMaxCompact_doubleCoset_diag v).1 (locMaxCompact_doubleCoset_diag v).2.1 (locMaxCompact_doubleCoset_diag v).2.2 hf_sph_char.1.2.2
    change quatHeckeT Q.D v (Q.φ v) K_sph f_sph = _ at hT; rw [hT, Fintype.sum_option]; dsimp only [Option.elim_none, Option.elim_some]; have hq_card : (Fintype.card (New.ResField v) : ℂ) = v.q := by rw [← Nat.card_eq_fintype_card, New.card_ResField]
    have hU_sum_inv : ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (uMat v b)) Q.f_D = ((v.q : ℂ) / α) • f_sph - Q.f_D := by
      have h_eq : ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (uMat v b)) f_sph = (v.q : ℂ) • f_sph := by rw [Finset.sum_congr rfl fun b _ ↦ by ext g idx; exact congrFun (hf_sph_char.1.2.2 _ (hlev_sph.1 _ ⟨_, rfl⟩) g) idx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hq_card]
      have hsplit : ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (uMat v b)) f_sph = α • Q.f_D + α • ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (uMat v b)) Q.f_D := by
        dsimp only [f_sph]; simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; rw [← hU_sum]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_; ext g idx; simp [W, quatRightTranslate, gamma0Rep, locEmb, mul_assoc]
      ext g idx; apply mul_left_cancel₀ hα_ne; have h1 : (α • ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (uMat v b)) Q.f_D) g idx = (α • (((v.q : ℂ) / α) • f_sph - Q.f_D)) g idx := by rw [smul_sub, smul_smul, mul_div_cancel₀ _ hα_ne, eq_sub_of_add_eq' (hsplit.symm.trans h_eq)]
      simpa using h1
    have hterm1 : quatRightTranslate W f_sph = α • f_sph + (ω_v - α ^ 2) • Q.f_D := by dsimp only [f_sph]; rw [map_add, map_smul, hRW_sq]; ext g idx; simp only [Pi.add_apply, Pi.smul_apply, pow_two]; ring
    have hterm2 : ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (gamma0Rep v b)) f_sph = ((v.q : ℂ) * ω_v / α) • f_sph + (α ^ 2 - ω_v) • Q.f_D := by
      dsimp only [f_sph]; simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hU_sum]
      have hcomm_sum : ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (gamma0Rep v b)) (quatRightTranslate W Q.f_D) = ω_v • ∑ b : New.ResField v, quatRightTranslate (locEmb Q.D v (Q.φ v) (uMat v b)) Q.f_D := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        have heq : locEmb Q.D v (Q.φ v) (gamma0Rep v b) * W = locEmb Q.D v (Q.φ v) (uMat v b) * Q.D.scalarAdelic (New.locIdele v (New.uniformizer v)) := by rw [← (Lib.HilbertGalois.Carayol.diagAtPlace_uniformizer_eq_scalarAdelic Q.D v (Q.φ v)).1]; simp only [W, gamma0Rep, QuatAlg.diagAtPlace]; rw [← map_mul (locEmb Q.D v (Q.φ v)), mul_assoc, wMat_mul_wMat, map_mul]; rfl
        ext g idx; dsimp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]; rw [mul_assoc g, heq, ← mul_assoc g, Q.f_D_mem.2]; rfl
      rw [hcomm_sum, hU_sum_inv, smul_sub, smul_smul, smul_smul]; ext g idx; dsimp only [f_sph]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, pow_two, mul_div_assoc']; field_simp [hα_ne]; ring
    rw [hterm1, hterm2]; ext g idx; simp only [Pi.add_apply, Pi.smul_apply, add_smul]; ring
  · rw [(Lib.HilbertGalois.Carayol.diagAtPlace_uniformizer_eq_scalarAdelic Q.D v (Q.φ v)).1]; ext1 g; exact hf_sph_char.2 (New.locIdele v (New.uniformizer v)) g
end IwahoriSpherical
end Lib.HilbertGalois.BaseChange
