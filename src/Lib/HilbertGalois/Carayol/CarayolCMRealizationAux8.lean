module

public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
public import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.PiTensorProduct

/-!
# Carayol CM Realization Helpers (Part 8): Right-Translated Basepoint Shift

Proves `exists_shifted_eigenform_data`: given a nonzero eigenform `f_D` at open level `K ≤ 𝒪ˣ`
with eigenvalues `(a_T, a_S)` outside `S` and a target finite split set `T_approx` disjoint from `S`,
shifts `f_D` to `f_D' z g := f_D z (g * q₀)` with `f_D' z₀ 1 ≠ 0`, an approximated conjugate order
`𝒪'`, open level `K' ≤ 𝒪'ˣ`, and matching `IsMaximalCompactAt` + `(a_T, a_S)` outside `S' ⊇ S`
disjoint from `T_approx`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ShiftEigenform

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma continuous_mul_const_quatAdelic (D : QuatAlg F) (q₀ : D.QuatAdelic) :
    Continuous (fun x : D.QuatAdelic ↦ q₀⁻¹ * x * q₀) := by
  let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  exact (continuous_const.mul continuous_id).mul continuous_const

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma exists_approx_unit_of_finset (D : QuatAlg F)
    (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (q₀ : D.QuatAdelic) (T : Finset (New.FinPlace F))
    (hT : ∀ v ∈ T, D.IsSplitAtFinPlace v) :
    ∃ γ_t : D.Carrierˣ, ∀ v ∈ T, ∀ hv : D.IsSplitAtFinPlace v,
      ∀ i j : Fin 2,
        Valued.v (((φ v hv) (quatMap (New.evalAt v)
          (q₀⁻¹.val * (D.diagEmb γ_t).val)) - 1) i j) < 1 := by
  classical
  by_cases hTe : T = ∅
  · subst hTe; exact ⟨1, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hTe
  let eqv := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0
    (algebraMap F (New.𝔸f F) D.b)
  let tup : D.AdelicRing → (Fin 4 → New.𝔸f F) := fun z ↦ eqv z
  have htup_inv : Function.LeftInverse (fun u : Fin 4 → New.𝔸f F ↦ ⟨u 0, u 1, u 2, u 3⟩) tup :=
    fun z ↦ QuaternionAlgebra.ext rfl rfl rfl rfl
  let U : Set (Fin 4 → New.𝔸f F) :=
    { u | ∀ v ∈ T, ∀ hv : D.IsSplitAtFinPlace v, ∀ i j : Fin 2,
        Valued.v (((φ v hv) (quatMap (New.evalAt v)
          (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩)) - 1) i j) < 1 }
  have hU_open : IsOpen U := by
    have hfin : U = ⋂ v ∈ T, ⋂ hv : D.IsSplitAtFinPlace v, ⋂ i : Fin 2, ⋂ j : Fin 2,
        { u : Fin 4 → New.𝔸f F | Valued.v (((φ v hv) (quatMap (New.evalAt v)
          (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩)) - 1) i j) < 1 } := by
      ext u; simp [U]
    rw [hfin]
    refine T.finite_toSet.isOpen_biInter fun v _ ↦ isOpen_iInter_of_finite fun hv ↦
      isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    let ψ := φ v hv
    let e0 := ψ ⟨1, 0, 0, 0⟩ i j; let e1 := ψ ⟨0, 1, 0, 0⟩ i j
    let e2 := ψ ⟨0, 0, 1, 0⟩ i j; let e3 := ψ ⟨0, 0, 0, 1⟩ i j
    have h_lin (x : D.atFinPlace v) : (ψ x) i j =
        x.re * e0 + x.imI * e1 + x.imJ * e2 + x.imK * e3 := by
      have hx : x = x.re • ⟨1, 0, 0, 0⟩ + x.imI • ⟨0, 1, 0, 0⟩ +
          x.imJ • ⟨0, 0, 1, 0⟩ + x.imK • ⟨0, 0, 0, 1⟩ :=
        QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        e0, e1, e2, e3]
    have hev (z : D.AdelicRing) : (quatMap (New.evalAt v) z : D.atFinPlace v) =
        ⟨z.re v, z.imI v, z.imJ v, z.imK v⟩ := rfl
    have hcont_mul : Continuous fun u : Fin 4 → New.𝔸f F ↦
        (ψ (quatMap (New.evalAt v) (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩))) i j := by
      let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
      have hq_cont : Continuous fun u : Fin 4 → New.𝔸f F ↦
          q₀⁻¹.val * (⟨u 0, u 1, u 2, u 3⟩ : D.AdelicRing) :=
        continuous_const.mul (continuous_induced_rng.mpr (continuous_pi fun k ↦ by
          fin_cases k <;> exact continuous_apply _))
      have hcoord (k : Fin 4) : Continuous fun u : Fin 4 → New.𝔸f F ↦
          eqv (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩) k :=
        (continuous_apply k).comp (continuous_induced_dom.comp hq_cont)
      have hc0 := (New.continuous_evalAt v).comp (hcoord 0)
      have hc1 := (New.continuous_evalAt v).comp (hcoord 1)
      have hc2 := (New.continuous_evalAt v).comp (hcoord 2)
      have hc3 := (New.continuous_evalAt v).comp (hcoord 3)
      refine Continuous.congr ?_ fun u ↦ (h_lin _).symm
      exact (((hc0.mul continuous_const).add (hc1.mul continuous_const)).add
        (hc2.mul continuous_const)).add (hc3.mul continuous_const)
    have hopen_ball : IsOpen { x : New.LocField v | Valued.v (x - 1) < 1 } :=
      isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨1, fun _ hy ↦ hy⟩)
        fun y hy ↦ by
          have hy' : Valued.v (y - x) < 1 := by simpa using hy
          change Valued.v (y - 1) < 1; rw [show y - 1 = (y - x) + (x - 1) by ring]
          exact Valued.v.map_add_lt hy' hx
    have hopen_zero : IsOpen { x : New.LocField v | Valued.v x < 1 } :=
      isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨1, fun _ hy ↦ hy⟩)
        fun y hy ↦ by
          have hy' : Valued.v (y - x) < 1 := by simpa using hy
          change Valued.v y < 1; rw [show y = (y - x) + x by ring]
          exact Valued.v.map_add_lt hy' hx
    by_cases hij : i = j
    · subst hij
      have heq_set : {u : Fin 4 → New.𝔸f F | Valued.v (((φ v hv) (quatMap (New.evalAt v)
          (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩)) - 1) i i) < 1} =
          (fun u ↦ ψ (quatMap (New.evalAt v) (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩)) i i) ⁻¹'
            {x : New.LocField v | Valued.v (x - 1) < 1} := by
        ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.sub_apply, Matrix.one_apply_eq, ψ]
      rw [heq_set]; exact hopen_ball.preimage hcont_mul
    · have heq_set : {u : Fin 4 → New.𝔸f F | Valued.v (((φ v hv) (quatMap (New.evalAt v)
          (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩)) - 1) i j) < 1} =
          (fun u ↦ ψ (quatMap (New.evalAt v) (q₀⁻¹.val * ⟨u 0, u 1, u 2, u 3⟩)) i j) ⁻¹'
            {x : New.LocField v | Valued.v x < 1} := by
        ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.sub_apply,
          Matrix.one_apply_ne hij, sub_zero, ψ]
      rw [heq_set]; exact hopen_zero.preimage hcont_mul
  have hq₀_mem : tup q₀.val ∈ U := fun v _ hv i j ↦ by
    have h1 : (⟨(tup q₀.val) 0, (tup q₀.val) 1, (tup q₀.val) 2, (tup q₀.val) 3⟩ : D.AdelicRing) =
        q₀.val := htup_inv q₀.val
    have h1m : quatMap (New.evalAt v) (1 : D.AdelicRing) = (1 : D.atFinPlace v) :=
      QuaternionAlgebra.ext (map_one _) (map_zero _) (map_zero _) (map_zero _)
    rw [h1, ← Units.val_mul, inv_mul_cancel, Units.val_one, h1m, map_one, sub_self]
    simp
  have hdense : DenseRange (fun r : Fin 4 → F ↦ fun k : Fin 4 ↦ algebraMap F (New.𝔸f F) (r k)) :=
    DenseRange.piMap fun _ ↦ New.denseRange_algebraMap_finAdele
  obtain ⟨r, hr⟩ := hdense.exists_mem_open hU_open ⟨tup q₀.val, hq₀_mem⟩
  let γ : D.Carrier := ⟨r 0, r 1, r 2, r 3⟩
  have hγ_quat : (⟨algebraMap F (New.𝔸f F) (r 0), algebraMap F (New.𝔸f F) (r 1),
      algebraMap F (New.𝔸f F) (r 2), algebraMap F (New.𝔸f F) (r 3)⟩ : D.AdelicRing) =
      quatMap (algebraMap F (New.𝔸f F)) γ := rfl
  have hv₀_sp : D.IsSplitAtFinPlace v₀ := hT v₀ hv₀
  have hM0 (i j : Fin 2) : Valued.v (((φ v₀ hv₀_sp) (quatMap (New.evalAt v₀)
      (q₀⁻¹.val * quatMap (algebraMap F (New.𝔸f F)) γ)) - 1) i j) < 1 := hr v₀ hv₀ hv₀_sp i j
  let M0 := (φ v₀ hv₀_sp) (quatMap (New.evalAt v₀) (q₀⁻¹.val * quatMap (algebraMap F (New.𝔸f F)) γ))
  have hM0_sub (i j : Fin 2) : Valued.v ((M0 - 1) i j) < 1 := hM0 i j
  have hM0_00 : Valued.v (M0 0 0 - 1) < 1 := by
    simpa [Matrix.sub_apply] using hM0_sub 0 0
  have hM0_11 : Valued.v (M0 1 1 - 1) < 1 := by
    simpa [Matrix.sub_apply] using hM0_sub 1 1
  have hM0_01 : Valued.v (M0 0 1) < 1 := by
    simpa [Matrix.sub_apply] using hM0_sub 0 1
  have hM0_10 : Valued.v (M0 1 0) < 1 := by
    simpa [Matrix.sub_apply] using hM0_sub 1 0
  have hdet0 : Valued.v (M0.det - 1) < 1 := by
    have hm11 : Valued.v (M0 1 1) ≤ 1 := by
      rw [show M0 1 1 = 1 + (M0 1 1 - 1) by ring]
      exact Valued.v.map_add_le (by rw [map_one]) hM0_11.le
    have hd : M0.det - 1 = (M0 0 0 - 1) * M0 1 1 + (M0 1 1 - 1) - M0 0 1 * M0 1 0 := by
      rw [Matrix.det_fin_two]; ring
    rw [hd]
    refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ hM0_11) ?_
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le hM0_00 hm11
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le hM0_01 hM0_10.le
  have hdet0_ne : M0.det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, Valuation.map_neg, map_one] at hdet0; exact lt_irrefl _ hdet0
  have hnrd_ne : D.nrd γ ≠ 0 := fun hn0 ↦ by
    have hev_alg (x : F) : New.evalAt v₀ (algebraMap F (New.𝔸f F) x) = algebraMap F (New.LocField v₀) x :=
      rfl
    have hq0 : quatNrd (quatMap (New.evalAt v₀) (quatMap (algebraMap F (New.𝔸f F)) γ)) = 0 := by
      have hq_eq : quatNrd (quatMap (New.evalAt v₀) (quatMap (algebraMap F (New.𝔸f F)) γ)) =
          algebraMap F (New.LocField v₀) (D.nrd γ) := by
        let qv := quatMap (New.evalAt v₀) (quatMap (algebraMap F (New.𝔸f F)) γ)
        change (qv * star qv).re = _
        rw [QuaternionAlgebra.re_mul]
        have hc : qv.re = algebraMap F (New.LocField v₀) γ.re ∧ qv.imI = algebraMap F (New.LocField v₀) γ.imI ∧
            qv.imJ = algebraMap F (New.LocField v₀) γ.imJ ∧ qv.imK = algebraMap F (New.LocField v₀) γ.imK :=
          ⟨rfl, rfl, rfl, rfl⟩
        have hs : (star qv).re = qv.re ∧ (star qv).imI = -qv.imI ∧ (star qv).imJ = -qv.imJ ∧
            (star qv).imK = -qv.imK :=
          ⟨by rw [show (star qv).re = qv.re + 0 * qv.imI from rfl]; ring, rfl, rfl, rfl⟩
        have hab : New.evalAt v₀ (algebraMap F (New.𝔸f F) D.a) = algebraMap F (New.LocField v₀) D.a ∧
            New.evalAt v₀ (algebraMap F (New.𝔸f F) D.b) = algebraMap F (New.LocField v₀) D.b := ⟨rfl, rfl⟩
        rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hab.1, hab.2,
          show D.nrd γ = γ.re * γ.re - D.a * γ.imI * γ.imI - D.b * γ.imJ * γ.imJ +
              D.a * D.b * γ.imK * γ.imK from by
            rcases γ with ⟨_, _, _, _⟩; dsimp [QuatAlg.nrd, quatNrd]; simp; ring]
        simp only [map_add, map_sub, map_mul]; ring
      rw [hq_eq, hn0, map_zero]
    have hm_nrd : M0.det = quatNrd (quatMap (New.evalAt v₀)
        (q₀⁻¹.val * quatMap (algebraMap F (New.𝔸f F)) γ)) :=
      (quatNrd_algEquiv_mat_gen (φ v₀ hv₀_sp) _).symm
    rw [hm_nrd, map_mul, map_mul, hq0, mul_zero] at hdet0_ne
    exact hdet0_ne rfl
  let γ_inv : D.Carrier := (D.nrd γ)⁻¹ • star γ
  have hmul1 : γ * γ_inv = 1 := by
    have hsn : γ * star γ = ⟨D.nrd γ, 0, 0, 0⟩ := by
      rcases γ with ⟨_, _, _, _⟩; ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
    rw [mul_smul_comm, hsn]
    ext <;> simp [hnrd_ne, Algebra.smul_def]
  have hmul2 : γ_inv * γ = 1 := by
    have hsn : star γ * γ = ⟨D.nrd γ, 0, 0, 0⟩ := by
      rcases γ with ⟨_, _, _, _⟩; ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
    rw [smul_mul_assoc, hsn]
    ext <;> simp [hnrd_ne, Algebra.smul_def]
  exact ⟨⟨γ, γ_inv, hmul1, hmul2⟩, fun v hvT hv i j ↦ hr v hvT hv i j⟩

omit [IsTotallyReal F] [Algebra F New.Ω] in
def conjCarrierEquiv (D : QuatAlg F) (γ : D.Carrierˣ) : D.Carrier ≃+* D.Carrier where
  toFun x := γ.val * x * γ⁻¹.val
  invFun x := γ⁻¹.val * x * γ.val
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

omit [IsTotallyReal F] [Algebra F New.Ω] in
def conjQuatOrder (D : QuatAlg F) (𝒪 : D.QuatOrder) (γ : D.Carrierˣ) : D.QuatOrder where
  carrier := Subring.map (conjCarrierEquiv D γ).toRingHom 𝒪.carrier
  int_mem r := ⟨algebraMap F D.Carrier (r : F), 𝒪.int_mem r, by
    change γ.val * algebraMap F D.Carrier (r : F) * γ⁻¹.val = _
    rw [← Algebra.commutes, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  exists_fg := by
    classical
    obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
    refine ⟨s.image (conjCarrierEquiv D γ), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, hs_mem y hy, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨c, hy_eq⟩ := hs_span y hy
      have hinj : Function.Injective (conjCarrierEquiv D γ) := (conjCarrierEquiv D γ).injective
      refine ⟨fun z ↦ c ⟨((conjCarrierEquiv D γ).symm z.1), by
        obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp z.2
        rw [← hu_eq, RingEquiv.symm_apply_apply]; exact hu⟩, ?_⟩
      change γ.val * y * γ⁻¹.val = _
      conv_lhs => rw [hy_eq]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_bij (fun u _ ↦ ⟨conjCarrierEquiv D γ u.1, Finset.mem_image_of_mem _ u.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun u₁ _ u₂ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)))
        (fun z _ ↦ by
          obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp z.2
          exact ⟨⟨u, hu⟩, Finset.mem_univ _, Subtype.ext hu_eq⟩)
        fun u _ ↦ by
          have hmem' : (conjCarrierEquiv D γ).symm (conjCarrierEquiv D γ u.1) ∈ s := by
            rw [RingEquiv.symm_apply_apply]; exact u.2
          have hcu : c ⟨(conjCarrierEquiv D γ).symm (conjCarrierEquiv D γ u.1), hmem'⟩ = c u := by
            congr 1; exact Subtype.ext (RingEquiv.symm_apply_apply _ _)
          change γ.val * ((c u : F) • u.1) * γ⁻¹.val =
            (c ⟨(conjCarrierEquiv D γ).symm (conjCarrierEquiv D γ u.1), hmem'⟩ : F) •
              (γ.val * u.1 * γ⁻¹.val)
          rw [hcu]
          simp only [Algebra.smul_def]
          rw [← mul_assoc γ.val, ← Algebra.commutes, mul_assoc, mul_assoc, mul_assoc γ.val u.1]
  span_eq_top := Submodule.eq_top_iff'.mpr fun x ↦ by
    have hmem := (Submodule.eq_top_iff'.mp 𝒪.span_eq_top) ((conjCarrierEquiv D γ).symm x)
    refine Submodule.span_induction (p := fun y _ ↦ conjCarrierEquiv D γ y ∈
        Submodule.span F (Subring.map (conjCarrierEquiv D γ).toRingHom 𝒪.carrier : Set D.Carrier))
      (fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩)
      (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact (Submodule.span F _).add_mem ha hb)
      (fun r a _ ha ↦ by
        have hsm : conjCarrierEquiv D γ (r • a) = r • conjCarrierEquiv D γ a := by
          simp only [conjCarrierEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, Algebra.smul_def]
          rw [← mul_assoc γ.val, ← Algebra.commutes, mul_assoc, mul_assoc, mul_assoc γ.val a]
        rw [hsm]; exact (Submodule.span F _).smul_mem r ha) hmem
    |> fun h ↦ by simpa using h

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma localOrder_conjQuatOrder (D : QuatAlg F) (𝒪 : D.QuatOrder) (γ : D.Carrierˣ)
    (v : New.FinPlace F) (x : D.atFinPlace v) :
    x ∈ D.localOrder (conjQuatOrder D 𝒪 γ) v ↔
      (D.evalAt v (D.diagEmb γ)⁻¹).val * x * (D.evalAt v (D.diagEmb γ)).val ∈ D.localOrder 𝒪 v := by
  let g_v : (D.atFinPlace v)ˣ := D.evalAt v (D.diagEmb γ)
  let σ : D.atFinPlace v ≃+* D.atFinPlace v :=
    { toFun := fun z ↦ g_v.val * z * g_v⁻¹.val, invFun := fun z ↦ g_v⁻¹.val * z * g_v.val
      left_inv := fun z ↦ by simp [mul_assoc], right_inv := fun z ↦ by simp [mul_assoc]
      map_mul' := fun x y ↦ by simp [mul_assoc], map_add' := fun x y ↦ by simp [mul_add, add_mul] }
  have hev_alg (c : F) : New.evalAt v (algebraMap F (New.𝔸f F) c) = algebraMap F (New.LocField v) c :=
    rfl
  have hσ_map (a : D.Carrier) :
      σ (quatMap (algebraMap F (New.LocField v)) a) =
        quatMap (algebraMap F (New.LocField v)) (conjCarrierEquiv D γ a) := by
    have hq : g_v.val = quatMap (algebraMap F (New.LocField v)) γ.val :=
      QuaternionAlgebra.ext (hev_alg _) (hev_alg _) (hev_alg _) (hev_alg _)
    have hqi : g_v⁻¹.val = quatMap (algebraMap F (New.LocField v)) γ⁻¹.val :=
      QuaternionAlgebra.ext (hev_alg _) (hev_alg _) (hev_alg _) (hev_alg _)
    change g_v.val * quatMap (algebraMap F (New.LocField v)) a * g_v⁻¹.val = _
    rw [hq, hqi, ← map_mul, ← map_mul]; rfl
  have hσ_loc (c : New.LocInt v) :
      σ ((algebraMap (New.LocField v) (D.atFinPlace v) ∘
        algebraMap (New.LocInt v) (New.LocField v)) c) =
      (algebraMap (New.LocField v) (D.atFinPlace v) ∘
        algebraMap (New.LocInt v) (New.LocField v)) c := by
    change g_v.val * algebraMap (New.LocField v) (D.atFinPlace v) c.val * g_v⁻¹.val = _
    rw [← Algebra.commutes, mul_assoc (algebraMap (New.LocField v) (D.atFinPlace v) c.val),
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]; rfl
  have heq : (D.localOrder (conjQuatOrder D 𝒪 γ) v) = (D.localOrder 𝒪 v).map σ.toRingHom := by
    refine le_antisymm (Subring.closure_le.mpr ?_) (Subring.map_le_iff_le_comap.mpr
      (Subring.closure_le.mpr ?_))
    · rintro y (⟨c, rfl⟩ | ⟨q', ⟨q, hq, rfl⟩, rfl⟩)
      · exact ⟨_, Subring.subset_closure (Or.inl ⟨c, rfl⟩), hσ_loc c⟩
      · exact ⟨_, Subring.subset_closure (Or.inr ⟨q, hq, rfl⟩), hσ_map q⟩
    · rintro y (⟨c, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Subring.mem_comap.mpr (by
          change σ _ ∈ _; rw [hσ_loc c]; exact Subring.subset_closure (Or.inl ⟨c, rfl⟩))
      · exact Subring.mem_comap.mpr (by
          change σ _ ∈ _; rw [hσ_map q]
          exact Subring.subset_closure (Or.inr ⟨_, ⟨q, hq, rfl⟩, rfl⟩))
  have hinv : σ.symm x = (D.evalAt v (D.diagEmb γ)⁻¹).val * x * (D.evalAt v (D.diagEmb γ)).val := by
    change g_v⁻¹.val * x * g_v.val = _; simp [g_v, map_inv]
  rw [heq, ← hinv]; exact Subring.mem_map_equiv (f := σ)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_pos_nat_basis_mem (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      (M₀ : F) • (1 : D.Carrier) ∈ 𝒪.carrier ∧
      (M₀ : F) • (⟨0, 1, 0, 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧
      (M₀ : F) • (⟨0, 0, 1, 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧
      (M₀ : F) • (⟨0, 0, 0, 1⟩ : D.Carrier) ∈ 𝒪.carrier := by
  have one_vec (x : D.Carrier) : ∃ n : ℕ, 0 < n ∧ (n : F) • x ∈ 𝒪.carrier := by
    obtain ⟨c, hc, hsum⟩ := Submodule.mem_span_set.mp (𝒪.span_eq_top ▸ Submodule.mem_top : x ∈ _)
    let vals : c.support → New.𝔸f F := fun y ↦ algebraMap F (New.𝔸f F) (c y.1)
    obtain ⟨n, hn0, hn_mem⟩ := New.exists_forall_mul_mem_Ô vals
    refine ⟨n, Nat.pos_of_ne_zero hn0, ?_⟩
    rw [← hsum, Finsupp.sum, Finset.smul_sum, ← Finset.sum_attach c.support]
    refine 𝒪.carrier.sum_mem fun y _ ↦ ?_
    have hint : IsIntegral ℤ ((n : F) * c y.1) := New.algebraMap_mem_Ô.mp <| by
      simpa [vals, map_mul, map_natCast] using hn_mem y
    let r : 𝓞 F := ⟨(n : F) * c y.1, hint⟩
    rw [show (n : F) • (c y.1 • y.1) = algebraMap F D.Carrier (r : F) * y.1 by
      rw [← Algebra.smul_def, smul_smul]; rfl]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem r) (hc y.2)
  obtain ⟨n0, _, h0⟩ := one_vec 1
  obtain ⟨n1, _, h1⟩ := one_vec ⟨0, 1, 0, 0⟩
  obtain ⟨n2, _, h2⟩ := one_vec ⟨0, 0, 1, 0⟩
  obtain ⟨n3, _, h3⟩ := one_vec ⟨0, 0, 0, 1⟩
  let M₀ := n0 * n1 * n2 * n3
  have scale_mem {k : ℕ} (m : ℕ) (x : D.Carrier) (hx : (k : F) • x ∈ 𝒪.carrier)
      (hkm : (m : F) * (k : F) = (M₀ : F)) : (M₀ : F) • x ∈ 𝒪.carrier := by
    have heq : (M₀ : F) • x = algebraMap F D.Carrier ((m : 𝓞 F) : F) * ((k : F) • x) := by
      rw [← hkm, ← smul_smul, ← Algebra.smul_def]; simp
    rw [heq]; exact 𝒪.carrier.mul_mem (𝒪.int_mem (m : 𝓞 F)) hx
  refine ⟨M₀, by positivity, scale_mem (n1 * n2 * n3) 1 h0 (by simp [M₀]; ring),
    scale_mem (n0 * n2 * n3) ⟨0, 1, 0, 0⟩ h1 (by simp [M₀]; ring),
    scale_mem (n0 * n1 * n3) ⟨0, 0, 1, 0⟩ h2 (by simp [M₀]; ring),
    scale_mem (n0 * n1 * n2) ⟨0, 0, 0, 1⟩ h3 (by simp [M₀])⟩

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma cofinite_mem_localOrder (D : QuatAlg F) (𝒪 : D.QuatOrder) (g : D.QuatAdelic) :
    Set.Finite { v : New.FinPlace F |
      ¬ ((D.evalAt v g).val ∈ D.localOrder 𝒪 v ∧ (D.evalAt v g⁻¹).val ∈ D.localOrder 𝒪 v) } := by
  obtain ⟨M₀, hM₀, h0, h1, h2, h3⟩ := exists_pos_nat_basis_mem D 𝒪
  have : NeZero M₀ := ⟨hM₀.ne'⟩
  have hfin_M : Set.Finite { v : New.FinPlace F | (M₀ : 𝓞 F) ∈ v.asIdeal } :=
    New.finite_natCast_mem M₀
  have hfin_c (a : New.𝔸f F) : Set.Finite { v : New.FinPlace F | a v ∉ New.LocInt v } :=
    Filter.eventually_cofinite.mp a.property
  have hsub : { v : New.FinPlace F |
      ¬ ((D.evalAt v g).val ∈ D.localOrder 𝒪 v ∧ (D.evalAt v g⁻¹).val ∈ D.localOrder 𝒪 v) } ⊆
      { v | (M₀ : 𝓞 F) ∈ v.asIdeal } ∪
        { v | g.val.re v ∉ New.LocInt v } ∪ { v | g.val.imI v ∉ New.LocInt v } ∪
        { v | g.val.imJ v ∉ New.LocInt v } ∪ { v | g.val.imK v ∉ New.LocInt v } ∪
        { v | g⁻¹.val.re v ∉ New.LocInt v } ∪ { v | g⁻¹.val.imI v ∉ New.LocInt v } ∪
        { v | g⁻¹.val.imJ v ∉ New.LocInt v } ∪ { v | g⁻¹.val.imK v ∉ New.LocInt v } := by
    intro v hv
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hM, hr⟩, hi⟩, hj⟩, hk⟩, hri⟩, hii⟩, hji⟩, hki⟩ := hnot
    have hv_M : Valued.v (M₀ : New.LocField v) = 1 := by
      simpa using New.v_algebraMap_eq_one hM
    have hM_ne : (M₀ : New.LocField v) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hv_M; exact zero_ne_one hv_M
    have hMi_int : (M₀ : New.LocField v)⁻¹ ∈ New.LocInt v :=
      New.mem_LocInt.mpr (by rw [map_inv₀, hv_M, inv_one])
    have mem_of_coords (x : D.atFinPlace v) (xr : x.re ∈ New.LocInt v)
        (xi : x.imI ∈ New.LocInt v) (xj : x.imJ ∈ New.LocInt v) (xk : x.imK ∈ New.LocInt v) :
        x ∈ D.localOrder 𝒪 v := by
      let algLoc (a : New.LocField v) (ha : a ∈ New.LocInt v) : D.atFinPlace v :=
        (algebraMap (New.LocField v) (D.atFinPlace v) ∘
          algebraMap (New.LocInt v) (New.LocField v)) ⟨a, ha⟩
      let term (y : D.Carrier) (hy : (M₀ : F) • y ∈ 𝒪.carrier) (a : New.LocField v)
          (ha : a ∈ New.LocInt v) : D.atFinPlace v :=
        algLoc _ ((New.LocInt v).toSubring.mul_mem hMi_int ha) *
          quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • y)
      have hmem_term (y : D.Carrier) (hy : (M₀ : F) • y ∈ 𝒪.carrier) (a : New.LocField v)
          (ha : a ∈ New.LocInt v) : term y hy a ha ∈ D.localOrder 𝒪 v :=
        (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
          (Subring.subset_closure (Or.inr ⟨_, hy, rfl⟩))
      have hx_eq : x = term 1 h0 x.re xr + term ⟨0, 1, 0, 0⟩ h1 x.imI xi +
          term ⟨0, 0, 1, 0⟩ h2 x.imJ xj + term ⟨0, 0, 0, 1⟩ h3 x.imK xk := by
        rcases x with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (simp [term, algLoc, quatMap]; field_simp [hM_ne])
      rw [hx_eq]; exact (D.localOrder 𝒪 v).add_mem ((D.localOrder 𝒪 v).add_mem
        ((D.localOrder 𝒪 v).add_mem (hmem_term _ h0 _ xr) (hmem_term _ h1 _ xi))
        (hmem_term _ h2 _ xj)) (hmem_term _ h3 _ xk)
    exact hv ⟨mem_of_coords _ hr hi hj hk, mem_of_coords _ hri hii hji hki⟩
  exact ((((((((hfin_M.union (hfin_c g.val.re)).union (hfin_c g.val.imI)).union (hfin_c g.val.imJ)).union (hfin_c g.val.imK)).union (hfin_c g⁻¹.val.re)).union (hfin_c g⁻¹.val.imI)).union (hfin_c g⁻¹.val.imJ)).union (hfin_c g⁻¹.val.imK)).subset hsub
end ShiftEigenform
end Lib.HilbertGalois.Carayol
