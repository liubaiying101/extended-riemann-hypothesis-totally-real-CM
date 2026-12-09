module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP12
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP03
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_supp (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    (g : GL (Fin 2) (New.LocField v₀)) (hg : localGL2Depth0TestFn v₀ K₂ θ g ≠ 0) :
    g ∈ New.localIntGL (Fin 2) v₀ := by
  by_contra hnot
  have hnot' : ¬ ∃ M : GL (Fin 2) (New.LocInt v₀),
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M = g :=
    fun h => hnot (mem_localIntGL_iff_exists_lift.mpr h)
  exact hg (by simp [localGL2Depth0TestFn, hnot'])

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_biinv_zero (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    (u : GL (Fin 2) (New.LocField v₀)) (hu : u ∈ New.localCongruence (Fin 2) v₀ 0)
    (g : GL (Fin 2) (New.LocField v₀)) :
    localGL2Depth0TestFn v₀ K₂ θ (u * g) = localGL2Depth0TestFn v₀ K₂ θ g ∧
    localGL2Depth0TestFn v₀ K₂ θ (g * u) = localGL2Depth0TestFn v₀ K₂ θ g := by
  obtain ⟨hu_int, hred⟩ := New.mem_localCongruence_zero.mp hu
  obtain ⟨U, hU⟩ := mem_localIntGL_iff_exists_lift.mp hu_int
  have hU_red : Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) U = 1 := by
    have hsub : (⟨u, hu_int⟩ : New.intGL (Fin 2) _) =
        ⟨Matrix.GeneralLinearGroup.map (New.LocInt v₀).subtype U, U, rfl⟩ := Subtype.ext hU.symm
    rw [hsub] at hred
    exact hred
  by_cases hg : g ∈ New.localIntGL (Fin 2) v₀
  · obtain ⟨M, rfl⟩ := mem_localIntGL_iff_exists_lift.mp hg
    rw [← hU, ← map_mul, ← map_mul, localGL2Depth0TestFn_eval_int, localGL2Depth0TestFn_eval_int,
      localGL2Depth0TestFn_eval_int, map_mul, map_mul, hU_red, one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  · have hug : u * g ∉ New.localIntGL (Fin 2) v₀ := fun h =>
      hg (by simpa using (New.localIntGL (Fin 2) v₀).mul_mem ((New.localIntGL (Fin 2) v₀).inv_mem hu_int) h)
    have hgu : g * u ∉ New.localIntGL (Fin 2) v₀ := fun h =>
      hg (by simpa using (New.localIntGL (Fin 2) v₀).mul_mem h ((New.localIntGL (Fin 2) v₀).inv_mem hu_int))
    have h0 : ∀ x, x ∉ New.localIntGL (Fin 2) v₀ → localGL2Depth0TestFn v₀ K₂ θ x = 0 :=
      fun x hx => by by_contra h; exact hx (localGL2Depth0TestFn_supp v₀ θ x h)
    rw [h0 _ hug, h0 _ hgu, h0 _ hg]
    exact ⟨rfl, rfl⟩

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_conj (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ)
    (k : GL (Fin 2) (New.LocField v₀)) (hk : k ∈ New.localIntGL (Fin 2) v₀)
    (g : GL (Fin 2) (New.LocField v₀)) :
    localGL2Depth0TestFn v₀ K₂ θ (k⁻¹ * g * k) = localGL2Depth0TestFn v₀ K₂ θ g := by
  obtain ⟨K₀, rfl⟩ := mem_localIntGL_iff_exists_lift.mp hk
  by_cases hg : g ∈ New.localIntGL (Fin 2) v₀
  · obtain ⟨M, rfl⟩ := mem_localIntGL_iff_exists_lift.mp hg
    rw [← map_inv, ← map_mul, ← map_mul, localGL2Depth0TestFn_eval_int,
      localGL2Depth0TestFn_eval_int, map_mul, map_mul, map_inv,
      depth0CuspidalChar_conj v₀ K₂ hdeg θ]
  · have hconj_not : (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) K₀)⁻¹ *
        g * Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) K₀ ∉
        New.localIntGL (Fin 2) v₀ := by
      intro hc
      apply hg
      have heq : g = (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) K₀) *
          ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) K₀)⁻¹ *
            g * Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) K₀) *
          (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) K₀)⁻¹ := by
        group
      rw [heq]
      exact (New.localIntGL (Fin 2) v₀).mul_mem
        ((New.localIntGL (Fin 2) v₀).mul_mem hk hc) ((New.localIntGL (Fin 2) v₀).inv_mem hk)
    have h0 : ∀ x, x ∉ New.localIntGL (Fin 2) v₀ → localGL2Depth0TestFn v₀ K₂ θ x = 0 :=
      fun x hx => by by_contra h; exact hx (localGL2Depth0TestFn_supp v₀ θ x h)
    rw [h0 _ hconj_not, h0 _ hg]

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_cent (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ)
    {ω : (New.LocInt v₀)ˣ →* ℂˣ}
    (hθ_ext : ∀ u : (New.LocInt v₀)ˣ,
      θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom
        (Units.map (IsLocalRing.residue (New.LocInt v₀)).toMonoidHom u)) = ω u)
    (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)) :
    localGL2Depth0TestFn v₀ K₂ θ
      (Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
      ((ω u)⁻¹ : ℂ) * localGL2Depth0TestFn v₀ K₂ θ g := by
  let z_int : GL (Fin 2) (New.LocInt v₀) := Matrix.GeneralLinearGroup.scalar (Fin 2) u
  have hz_eq : Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) =
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) z_int := by
    apply Units.ext; ext i j
    by_cases hij : i = j <;> simp [z_int, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hij]
  have hz_int : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) z_int ∈
      New.localIntGL (Fin 2) v₀ := ⟨z_int, rfl⟩
  rw [hz_eq]
  by_cases hg : g ∈ New.localIntGL (Fin 2) v₀
  · obtain ⟨M, rfl⟩ := mem_localIntGL_iff_exists_lift.mp hg
    rw [← map_mul, localGL2Depth0TestFn_eval_int, localGL2Depth0TestFn_eval_int, map_mul]
    have hz_red : Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) z_int =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (IsLocalRing.residue (New.LocInt v₀)).toMonoidHom u) := by
      apply Units.ext; ext i j
      by_cases hij : i = j <;> simp [z_int, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hij]
    have h1 : Finite (New.ResField v₀) := New.instFiniteResField v₀
    have h2 : FiniteDimensional (New.ResField v₀) K₂ := .of_finrank_pos (hdeg ▸ Nat.zero_lt_two)
    have h3 : Finite K₂ := Module.finite_of_finite (New.ResField v₀)
    have h4 : Finite K₂ˣ := inferInstance
    rw [hz_red, depth0CuspidalChar_scalar_mul v₀ K₂ hdeg θ, map_mul, finite_hom_conj_eq_inv,
      hθ_ext u]
  · have hzg : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) z_int * g ∉
        New.localIntGL (Fin 2) v₀ := fun h =>
      hg (by simpa using (New.localIntGL (Fin 2) v₀).mul_mem ((New.localIntGL (Fin 2) v₀).inv_mem hz_int) h)
    have h0 : ∀ x, x ∉ New.localIntGL (Fin 2) v₀ → localGL2Depth0TestFn v₀ K₂ θ x = 0 :=
      fun x hx => by by_contra h; exact hx (localGL2Depth0TestFn_supp v₀ θ x h)
    rw [h0 _ hzg, h0 _ hg, mul_zero]

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_idemp (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] {θ : K₂ˣ →* ℂˣ} (hreg : IsRegularDepth0Char v₀ K₂ θ)
    (g : GL (Fin 2) (New.LocField v₀)) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (((v₀.q : ℂ) - 1) / (Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ)) *
      (∑' r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ 0).subgroupOf (New.localIntGL (Fin 2) v₀),
        localGL2Depth0TestFn v₀ K₂ θ r.out.1 *
          localGL2Depth0TestFn v₀ K₂ θ (r.out.1⁻¹ * g)) =
      localGL2Depth0TestFn v₀ K₂ θ g := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  let _ : Fintype k := Fintype.ofFinite k
  let K := New.localIntGL (Fin 2) v₀
  let H₀ := (New.localCongruence (Fin 2) v₀ 0).subgroupOf K
  let redK (x : K) : GL (Fin 2) k := New.reduceGL ⟨x.1, x.2⟩
  have hredK_mul (x y : K) : redK (x * y) = redK x * redK y :=
    (congrArg New.reduceGL (Subtype.ext rfl :
      (⟨(x * y).1, (x * y).2⟩ : New.intGL (Fin 2) Valued.v.integer) =
        ⟨x.1, x.2⟩ * ⟨y.1, y.2⟩)).trans (map_mul _ _ _)
  have hredK_inv (x : K) : redK x⁻¹ = (redK x)⁻¹ :=
    (congrArg New.reduceGL (Subtype.ext rfl :
      (⟨x⁻¹.1, x⁻¹.2⟩ : New.intGL (Fin 2) Valued.v.integer) =
        (⟨x.1, x.2⟩ : New.intGL (Fin 2) Valued.v.integer)⁻¹)).trans (map_inv _ _)
  have hredK_one (x : K) : redK x = 1 ↔ x ∈ H₀ := by
    have hx_iff := New.mem_localCongruence_zero (n := Fin 2) (w := v₀) (g := x.1)
    constructor
    · intro h
      exact hx_iff.mpr ⟨x.2, h⟩
    · intro h
      obtain ⟨hx', hx1⟩ := hx_iff.mp h
      exact hx1
  let e_quot_fn : K ⧸ H₀ → GL (Fin 2) k := fun q =>
    Quotient.liftOn' q redK fun a b hab => by
      have hrel : a⁻¹ * b ∈ H₀ := (QuotientGroup.leftRel_apply).mp hab
      have h1 : (redK a)⁻¹ * redK b = 1 := by
        rw [← hredK_inv, ← hredK_mul]; exact (hredK_one _).mpr hrel
      exact eq_of_inv_mul_eq_one h1
  have he_quot_bij : Function.Bijective e_quot_fn := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn' with | h a =>
      induction q₂ using Quotient.inductionOn' with | h b =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, ← hredK_one, hredK_mul, hredK_inv]
      have hab : redK a = redK b := h
      rw [hab, inv_mul_cancel]
    · intro M
      obtain ⟨⟨x, hx⟩, hM⟩ := New.reduceGL_surjective (n := Fin 2) (w := v₀) M
      exact ⟨((⟨x, hx⟩ : K) : K ⧸ H₀), hM⟩
  let e_quot : K ⧸ H₀ ≃ GL (Fin 2) k := Equiv.ofBijective e_quot_fn he_quot_bij
  have : Finite (K ⧸ H₀) := Finite.of_equiv _ e_quot.symm
  let _ : Fintype (K ⧸ H₀) := Fintype.ofFinite _
  rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
  by_cases hg : g ∈ K
  · obtain ⟨M, rfl⟩ := mem_localIntGL_iff_exists_lift.mp hg
    let M_int : K := ⟨Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M, M, rfl⟩
    let M_res : GL (Fin 2) k := redK M_int
    have hterm (r : K ⧸ H₀) :
        localGL2Depth0TestFn v₀ K₂ θ r.out.1 *
          localGL2Depth0TestFn v₀ K₂ θ (r.out.1⁻¹ *
            Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M) =
        starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ (e_quot r)) *
          starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ ((e_quot r)⁻¹ * M_res)) := by
      obtain ⟨R₀, hR₀⟩ := mem_localIntGL_iff_exists_lift.mp r.out.2
      have hR₀_eq : (⟨r.out.1, r.out.2⟩ : New.intGL (Fin 2) Valued.v.integer) =
          ⟨Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) R₀, R₀, rfl⟩ :=
        Subtype.ext hR₀.symm
      have heq_red : e_quot r = Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) R₀ := by
        have hr : (r.out : K ⧸ H₀) = r := QuotientGroup.out_eq' r
        calc e_quot r = e_quot (r.out : K ⧸ H₀) := by rw [hr]
          _ = redK r.out := rfl
          _ = New.reduceGL ⟨r.out.1, r.out.2⟩ := rfl
          _ = New.reduceGL ⟨Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) R₀, R₀, rfl⟩ :=
              congrArg New.reduceGL hR₀_eq
          _ = _ := rfl
      have hM_prod : r.out.1⁻¹ *
            Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M =
          Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) (R₀⁻¹ * M) := by
        rw [map_mul, map_inv, hR₀]
      rw [hM_prod, ← hR₀, localGL2Depth0TestFn_eval_int, localGL2Depth0TestFn_eval_int,
        heq_red, map_mul, map_inv]
      rfl
    simp_rw [hterm]
    rw [Fintype.sum_equiv e_quot _ (fun H =>
        starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ H) *
          starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ (H⁻¹ * M_res))) (fun _ => rfl)]
    rw [depth0CuspidalChar_conv hreg M_res]
    have hnum : (v₀.q : ℂ) - 1 ≠ 0 := by
      intro h0
      have hq1 : (v₀.q : ℝ) = 1 := by exact_mod_cast sub_eq_zero.mp h0
      linarith [show (2 : ℝ) ≤ v₀.q by exact_mod_cast v₀.one_lt_q]
    have hden : (Nat.card (GL (Fin 2) k) : ℂ) ≠ 0 := by
      have : Finite (GL (Fin 2) k) := inferInstance
      exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hM_res_eq : M_res = Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) M := rfl
    rw [hM_res_eq, ← localGL2Depth0TestFn_eval_int]
    dsimp only [k] at hden
    have heq1 : ((v₀.q : ℂ) - 1) / (Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ) *
        ((Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ) / ((v₀.q : ℂ) - 1)) = 1 := by
      field_simp [hnum, hden]
    rw [← mul_assoc, heq1, one_mul]
  · have hterm (r : K ⧸ H₀) :
        localGL2Depth0TestFn v₀ K₂ θ r.out.1 * localGL2Depth0TestFn v₀ K₂ θ (r.out.1⁻¹ * g) = 0 := by
      have hnot : r.out.1⁻¹ * g ∉ K := fun h =>
        hg (by simpa using K.mul_mem r.out.2 h)
      have h0 : localGL2Depth0TestFn v₀ K₂ θ (r.out.1⁻¹ * g) = 0 := by
        by_contra hnz; exact hnot (localGL2Depth0TestFn_supp v₀ θ _ hnz)
      rw [h0, mul_zero]
    have h0g : localGL2Depth0TestFn v₀ K₂ θ g = 0 := by
      by_contra hnz; exact hg (localGL2Depth0TestFn_supp v₀ θ _ hnz)
    simp_rw [hterm, Finset.sum_const_zero, mul_zero, h0g]

section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_eq_zero_of_ram (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (q : D.atFinPlace v₀) (hq : quatNrd q = 0) : q = 0 := by
  by_contra hq0
  apply hram
  rw [QuatAlg.isSplitAtFinPlace_iff]
  let K := New.LocField v₀
  let a : K := algebraMap F K D.a
  let b : K := algebraMap F K D.b
  have ha : a ≠ 0 := (map_ne_zero _).mpr D.ha
  have hb : b ≠ 0 := (map_ne_zero _).mpr D.hb
  rcases q with ⟨q₀, q₁, q₂, q₃⟩
  have hn' : q₀ ^ 2 - a * q₁ ^ 2 = b * (q₂ ^ 2 - a * q₃ ^ 2) := by
    simp [quatNrd] at hq
    linear_combination hq
  have hconic : ∃ x y : K, a * x ^ 2 + b * y ^ 2 = 1 := by
    by_cases hden : q₂ ^ 2 - a * q₃ ^ 2 = 0
    · by_cases h1 : q₁ = 0
      · have h0 : q₀ = 0 := sq_eq_zero_iff.mp (by
          rw [h1, hden, zero_pow two_ne_zero, mul_zero, sub_zero, mul_zero] at hn'
          exact hn')
        have h3 : q₃ ≠ 0 := fun h3 => hq0 (by
          have h2 : q₂ = 0 := sq_eq_zero_iff.mp (by rw [h3] at hden; simpa using hden)
          exact QuaternionAlgebra.ext h0 h1 h2 h3)
        exact ⟨q₂ / (a * q₃), 0, by field_simp [ha, h3]; linear_combination hden⟩
      · exact ⟨q₀ / (a * q₁), 0, by field_simp [ha, h1]; linear_combination hn' + b * hden⟩
    · set D0 := q₂ ^ 2 - a * q₃ ^ 2
      set c := (q₀ * q₂ - a * q₁ * q₃) / D0
      set d := (q₁ * q₂ - q₀ * q₃) / D0
      have hcd : c ^ 2 - a * d ^ 2 = b := by
        dsimp [c, d]; field_simp [hden]
        linear_combination (q₂ ^ 2 - a * q₃ ^ 2) * hn'
      by_cases hc : c = 0
      · have hd : d ≠ 0 := fun hd => hb (by rw [hc, hd] at hcd; simp at hcd; exact hcd.symm)
        exact ⟨(1 + a) / (2 * a), (1 - a) / (2 * a * d), by
          field_simp [ha, hd]; rw [hc] at hcd; linear_combination -(1 - a) ^ 2 * hcd⟩
      · exact ⟨d / c, 1 / c, by field_simp [hc]; linear_combination -hcd⟩
  exact hconic

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_sub_algebraMap (D : QuatAlg F) (v₀ : New.FinPlace F)
    (x : D.atFinPlace v₀) (s : New.LocField v₀) :
    quatNrd (x - algebraMap (New.LocField v₀) (D.atFinPlace v₀) s) =
      s ^ 2 - quatTrd x * s + quatNrd x := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  simp [quatNrd, quatTrd]
  ring

omit [NumberField.IsTotallyReal F] in
lemma quat_sq_sub_trd_add_nrd (D : QuatAlg F) (v₀ : New.FinPlace F)
    (x : D.atFinPlace v₀) :
    x ^ 2 - algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatTrd x) * x +
      algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd x) = 0 := by
  have htr : algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatTrd x) = ⟨quatTrd x, 0, 0, 0⟩ := rfl
  have hnr : algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd x) = ⟨quatNrd x, 0, 0, 0⟩ := rfl
  rw [htr, hnr]
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [quatTrd, quatNrd, sq] <;> ring

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_add (D : QuatAlg F) (v₀ : New.FinPlace F)
    (x y : D.atFinPlace v₀) :
    quatNrd (x + y) = quatNrd x + quatNrd y + quatTrd (x * star y) := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  rcases y with ⟨y₀, y₁, y₂, y₃⟩
  simp [quatNrd, quatTrd]
  ring

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_star (D : QuatAlg F) (v₀ : New.FinPlace F) (x : D.atFinPlace v₀) :
    quatNrd (star x) = quatNrd x := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  simp [quatNrd]

omit [NumberField.IsTotallyReal F] in
lemma quat_mul_inv_of_nrd_ne_zero (D : QuatAlg F) (v₀ : New.FinPlace F)
    {x : D.atFinPlace v₀} (hx : quatNrd x ≠ 0) :
    x * ((quatNrd x)⁻¹ • star x) = 1 ∧ ((quatNrd x)⁻¹ • star x) * x = 1 := by
  have hL : x * star x = algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd x) :=
    x.mul_star_eq_coe
  have hR_re : (star x * x).re = quatNrd x := by
    rcases x with ⟨x₀, x₁, x₂, x₃⟩; simp [quatNrd]
  have hR : star x * x = algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd x) := by
    rw [← hR_re]; exact x.star_mul_eq_coe
  have hinj : x * ((quatNrd x)⁻¹ • star x) =
      (quatNrd x)⁻¹ • (x * star x) := Algebra.mul_smul_comm _ _ _
  have hrinj : ((quatNrd x)⁻¹ • star x) * x =
      (quatNrd x)⁻¹ • (star x * x) := Algebra.smul_mul_assoc _ _ _
  have hcoe : (quatNrd x)⁻¹ • algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd x) = 1 := by
    rw [show algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd x) = ⟨quatNrd x, 0, 0, 0⟩ from rfl]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [inv_mul_cancel₀ hx]
  exact ⟨by rw [hinj, hL, hcoe], by rw [hrinj, hR, hcoe]⟩

end DivMaxOrder

end Lib.HilbertGalois.LCO
