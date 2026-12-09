module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import Lib.AlgebraicGeometry.Neron.Existence.HenselRoot
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Density of Rational Points over Henselian DVRs

Proves that on an integral smooth scheme over the fraction field `K` of a Henselian DVR `R`
admitting a `K`-rational point (in particular any abelian variety `A / K`), the `K`-rational points
are Zariski dense.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section HenselianDVR

variable (R : Type u) {K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]

include R in
/-- On an integral smooth scheme `X` over the fraction field `K` of a henselian DVR `R` admitting
a `K`-rational point, the `K`-rational points are Zariski dense in `X`. -/
theorem denseRange_ratPoints_of_smooth_of_henselianDVR {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [Smooth f] [IsIntegral X]
    (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 (Spec (.of K))) :
    DenseRange fun a : { a : Spec (.of K) ⟶ X // a ≫ f = 𝟙 (Spec (.of K)) } ↦
      a.val (closedPoint K) := by
  classical
  obtain ⟨V, hV, hx₀V, -⟩ := exists_isAffineOpen_mem_and_subset (x := x₀ (closedPoint K)) (U := ⊤) trivial
  have : Nonempty V := ⟨⟨x₀ (closedPoint K), hx₀V⟩⟩
  let A := Γ(X, V); have : IsDomain A := inferInstance
  let φ₀ : CommRingCat.of K ⟶ A := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top
  let : Algebra K A := φ₀.hom.toAlgebra
  have : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp
    ((RingHom.Smooth.respectsIso.cancel_left_isIso _ _).mpr (f.smooth_appLE (isAffineOpen_top _) hV le_top))
  have : Algebra.FinitePresentation K A := inferInstance
  have hx₀_le : (⊤ : (Spec (.of K)).Opens) ≤ x₀ ⁻¹ᵁ V := fun y _ ↦ Subsingleton.elim y (closedPoint K) ▸ hx₀V
  let ψ₀Hom : A ⟶ CommRingCat.of K := x₀.appLE V ⊤ hx₀_le ≫ (Scheme.ΓSpecIso (.of K)).hom
  have hφψ : φ₀ ≫ ψ₀Hom = 𝟙 (CommRingCat.of K) := by
    have hcomp : f.appLE ⊤ V le_top ≫ x₀.appLE V ⊤ hx₀_le =
        Scheme.Hom.appTop (Spec.map (𝟙 (CommRingCat.of K))) := by
      rw [Scheme.Hom.appLE_comp_appLE x₀ f ⊤ V ⊤ le_top hx₀_le]
      dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
      have h0 : x₀ ≫ f = Spec.map (𝟙 (CommRingCat.of K)) := hx₀.trans (Scheme.Spec.map_id _).symm
      rw [Scheme.Hom.congr_app h0 ⊤, Category.assoc, ← Functor.map_comp, ← op_comp]
      rfl
    dsimp only [φ₀, ψ₀Hom]
    rw [Category.assoc, ← Category.assoc (f.appLE ⊤ V le_top), hcomp,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  let ψ₀ : A →ₐ[K] K := { ψ₀Hom.hom with commutes' := fun k ↦ ConcreteCategory.congr_hom hφψ k }
  let p := RingHom.ker ψ₀.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime ψ₀.toRingHom; have : Algebra.IsSmoothAt K p := inferInstance
  obtain ⟨g₀, hg₀p, n, hAlg, hTower, hStd⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p)
  let := hAlg; have := hTower; have := hStd
  have hg₀0 : g₀ ≠ 0 := fun h ↦ hg₀p (by simp [p, h])
  let Pst := (Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := MvPolynomial (Fin n) K)
    (S := Localization.Away g₀)).some
  let P := Pst.P
  let : Algebra K P.Ring := ((algebraMap (MvPolynomial (Fin n) K) P.Ring).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) P.Ring := .of_algebraMap_eq' rfl
  let ψ : P.Ring →ₐ[K] K := (IsLocalization.Away.liftAlgHom g₀
    (isUnit_iff_ne_zero.mpr fun h ↦ hg₀p (RingHom.mem_ker.mpr h))).comp (Pst.equivRing.symm.restrictScalars K).toAlgHom
  let a : Fin n → K := fun i ↦ ψ (algebraMap (MvPolynomial (Fin n) K) P.Ring (MvPolynomial.X i))
  let t₀ : K := ψ P.X
  have hψ_mv (q : MvPolynomial (Fin n) K) : ψ (algebraMap (MvPolynomial (Fin n) K) P.Ring q) = MvPolynomial.eval a q := by
    induction q using MvPolynomial.induction_on with
    | C k => rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) P.Ring,
        ψ.commutes]; simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, a]
  let σ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)).toRingHom
  let f₁ := (P.f.map σ).comp (Polynomial.X + Polynomial.C (MvPolynomial.C t₀))
  let g₁ := (P.g.map σ).comp (Polynomial.X + Polynomial.C (MvPolynomial.C t₀))
  have hev_shift (Q : Polynomial (MvPolynomial (Fin n) K)) (x : Fin n → K) (t : K) :
      ((Q.map σ).comp (Polynomial.X + Polynomial.C (MvPolynomial.C t₀)) |>.map (MvPolynomial.eval x)).eval t =
        (Q.map (MvPolynomial.eval fun i ↦ x i + a i)).eval (t + t₀) := by
    have hcomp : ((MvPolynomial.eval x).comp σ : MvPolynomial (Fin n) K →+* K) =
        MvPolynomial.eval fun i ↦ x i + a i := by ext i <;> simp [σ]
    rw [Polynomial.map_comp, Polynomial.map_map, hcomp, Polynomial.eval_comp]; simp [Polynomial.map_add]
  have hev0 (Q : Polynomial (MvPolynomial (Fin n) K)) :
      ((Q.map σ).comp (Polynomial.X + Polynomial.C (MvPolynomial.C t₀)) |>.map (MvPolynomial.eval 0)).eval 0 =
        ψ (Polynomial.aeval P.X Q) := by
    rw [hev_shift, show (fun i ↦ (0 : Fin n → K) i + a i) = a from funext fun _ ↦ zero_add _,
      zero_add, Polynomial.eval_map, Polynomial.aeval_def,
      show ψ (Polynomial.eval₂ (algebraMap (MvPolynomial (Fin n) K) P.Ring) P.X Q) =
        ψ.toRingHom (Polynomial.eval₂ (algebraMap (MvPolynomial (Fin n) K) P.Ring) P.X Q) from rfl,
      Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun q ↦ (hψ_mv q).symm
  have hf₁0 : (f₁.map (MvPolynomial.eval 0)).eval 0 = 0 := by rw [hev0, P.hasMap_X.1, map_zero]
  have hg₁0 : (g₁.map (MvPolynomial.eval 0)).eval 0 ≠ 0 := by rw [hev0]; exact (P.hasMap_X.2.map ψ).ne_zero
  have hf₁'0 : (f₁.derivative.map (MvPolynomial.eval 0)).eval 0 ≠ 0 := by
    rw [show f₁.derivative = (P.f.derivative.map σ).comp (Polynomial.X + Polynomial.C (MvPolynomial.C t₀)) by
      simp [f₁, Polynomial.derivative_comp, Polynomial.derivative_map], hev0]
    exact (P.hasMap_X.isUnit_derivative_f.map ψ).ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  let S_coeff : Finset K :=
    (f₁.support.biUnion fun j ↦ (f₁.coeff j).support.image (f₁.coeff j).coeff) ∪
    (g₁.support.biUnion fun j ↦ (g₁.coeff j).support.image (g₁.coeff j).coeff)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ S_coeff, ∃ r : R, algebraMap R K r = algebraMap R K π ^ N * k := by
    refine Finset.induction_on S_coeff ⟨0, by simp⟩ fun k S _ ⟨N, hN⟩ ↦ ?_
    obtain ⟨⟨r, _, hm⟩, hr⟩ := IsLocalization.surj (.powers π) k
    obtain ⟨m, rfl⟩ := hm
    refine ⟨N + m, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact ⟨π ^ N * r, by dsimp only at hr; simp only [map_mul, map_pow, pow_add, mul_assoc, ← hr]; ring⟩
    · obtain ⟨r', hr'⟩ := hN z hzS
      exact ⟨π ^ m * r', by simp only [map_mul, map_pow, hr']; ring⟩
  let clearPoly (Q : Polynomial (MvPolynomial (Fin n) K))
      (hQ : ∀ j ∈ Q.support, ∀ m ∈ (Q.coeff j).support, (Q.coeff j).coeff m ∈ S_coeff) :
      { Q₀ : Polynomial (MvPolynomial (Fin n) R) //
        Q₀.map (MvPolynomial.map (algebraMap R K)) = Polynomial.C (MvPolynomial.C (algebraMap R K π ^ N)) * Q } := by
    let lift (k : K) : R := if hk : k ∈ S_coeff then (hN k hk).choose else 0
    have hlift {k : K} (hk : k ∈ S_coeff) : algebraMap R K (lift k) = algebraMap R K π ^ N * k := by
      simp [lift, hk, (hN k hk).choose_spec]
    refine ⟨∑ j ∈ Q.support, Polynomial.C (∑ m ∈ (Q.coeff j).support,
        MvPolynomial.monomial m (lift ((Q.coeff j).coeff m))) * Polynomial.X ^ j, ?_⟩
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_sum, MvPolynomial.map_monomial]
    conv_rhs => rw [Q.as_sum_support_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul, ← map_sum]
    congr 2
    ext m
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hm
    · exact hlift (hQ j hj m (MvPolynomial.mem_support_iff.mpr hm))
    · rw [not_not.mp hm, mul_zero]
  obtain ⟨F₀, hF₀⟩ := clearPoly f₁ fun j hj m hm ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hm⟩)
  obtain ⟨G₀, hG₀⟩ := clearPoly g₁ fun j hj m hm ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hm⟩)
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hu : algebraMap R K π ^ N ≠ 0 := pow_ne_zero N (by simpa using hinj.ne hπ.ne_zero)
  have hF0_coeff : (F₀.coeff 0).coeff 0 = 0 := hinj (by
    have h0 := congrArg (fun Q ↦ (Q.coeff 0).coeff 0) hF₀
    simp only [Polynomial.coeff_map, MvPolynomial.coeff_map, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h0
    have hf1_0 : (f₁.coeff 0).coeff 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, MvPolynomial.eval_zero] at hf₁0
      exact hf₁0
    rw [hf1_0, mul_zero] at h0
    exact h0.trans (map_zero _).symm)
  have hF1_coeff : (F₀.coeff 1).coeff 0 ≠ 0 := fun h ↦ hf₁'0 (by
    have hd := congrArg (fun Q ↦ (Q.coeff 1).coeff 0) hF₀
    simp only [Polynomial.coeff_map, MvPolynomial.coeff_map, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, h,
      map_zero] at hd
    have hf1_1 : (f₁.coeff 1).coeff 0 = 0 := (mul_eq_zero.mp hd.symm).resolve_left hu
    simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_derivative,
      MvPolynomial.eval_zero, Nat.cast_zero, zero_add, mul_one]
    exact hf1_1)
  have hG0_coeff : (G₀.coeff 0).coeff 0 ≠ 0 := fun h ↦ hg₁0 (by
    have hg := congrArg (fun Q ↦ (Q.coeff 0).coeff 0) hG₀
    simp only [Polynomial.coeff_map, MvPolynomial.coeff_map, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, h,
      map_zero] at hg
    have hg1_0 : (g₁.coeff 0).coeff 0 = 0 := (mul_eq_zero.mp hg.symm).resolve_left hu
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, MvPolynomial.eval_zero]
    exact hg1_0)
  let c₁ := (F₀.coeff 1).coeff 0; let b₁ := (G₀.coeff 0).coeff 0; let d := π ^ 2 * c₁ ^ 2 * b₁
  have hd0 : d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hπ.ne_zero) (pow_ne_zero 2 hF1_coeff)) hG0_coeff
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  let q₀ : Spec Γ(X, V) := ⟨⊥, inferInstance⟩
  have hbg₀_ne : (X.basicOpen g₀ : Set X).Nonempty := ⟨hV.fromSpec q₀, by
    change q₀ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen g₀
    rw [hV.fromSpec_preimage_basicOpen]; exact hg₀0⟩
  obtain ⟨z, _, hzU, hz_bg⟩ := (inferInstance : IrreducibleSpace X).isPreirreducible_univ U (X.basicOpen g₀) hU
    (X.basicOpen g₀).isOpen (by simpa using hUne) (by simpa using hbg₀_ne)
  obtain ⟨h₁, hh₁U, hzh₁⟩ := hV.exists_basicOpen_le (V := ⟨U, hU⟩) ⟨z, hzU⟩ (X.basicOpen_le g₀ hz_bg)
  have hh₁0 : h₁ ≠ 0 := fun h0 ↦ by rw [h0, Scheme.basicOpen_zero] at hzh₁; exact hzh₁
  let h : Localization.Away g₀ := algebraMap A (Localization.Away g₀) h₁
  have hh0 : h ≠ 0 := fun hh ↦ hh₁0 ((IsLocalization.injective (Localization.Away g₀)
    (by rintro _ ⟨m, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hg₀0) m :
      (Submonoid.powers g₀ : Set A) ⊆ nonZeroDivisors A)) (by simpa [h] using hh))
  obtain ⟨⟨r, s_pow, hm⟩, hr⟩ := IsLocalization.surj (.powers (AdjoinRoot.mk P.f P.g)) ((Pst.equivRing.trans P.equivAwayAdjoinRoot) h)
  obtain ⟨k, rfl⟩ := hm
  dsimp only at hr
  let r' : P.Ring := P.equivAwayAdjoinRoot.symm (algebraMap (AdjoinRoot P.f) _ r)
  have hr'_eq : Pst.equivRing h * P.equivAwayAdjoinRoot.symm (algebraMap (AdjoinRoot P.f) _ (AdjoinRoot.mk P.f P.g ^ k)) = r' := by
    have h1 := congrArg P.equivAwayAdjoinRoot.symm hr
    simpa only [map_mul, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, map_pow, r'] using h1
  have hg_eq : P.equivAwayAdjoinRoot.symm (algebraMap (AdjoinRoot P.f) _ (AdjoinRoot.mk P.f P.g ^ k)) =
      Polynomial.aeval P.X P.g ^ k := by
    apply P.equivAwayAdjoinRoot.injective
    rw [AlgEquiv.apply_symm_apply, map_pow, map_pow]
    congr 1; symm
    change P.equivAwayAdjoinRoot.toAlgHom (Polynomial.aeval P.X P.g) = _
    rw [← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, show P.equivAwayAdjoinRoot P.X =
      algebraMap (AdjoinRoot P.f) _ (AdjoinRoot.root P.f) from P.lift_X _
        ⟨by rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero],
         by rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq]; exact IsLocalization.Away.algebraMap_isUnit _⟩,
      Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
  have : IsDomain (Localization.Away g₀) := IsLocalization.isDomain_localization
    (by rintro _ ⟨m, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hg₀0) m :
      (Submonoid.powers g₀ : Set A) ⊆ nonZeroDivisors A)
  have : IsDomain P.Ring := Function.Injective.isDomain _ Pst.equivRing.symm.injective
  have hr'0 : r' ≠ 0 := fun h0 ↦ by
    rw [h0, hg_eq] at hr'_eq
    exact (mul_eq_zero.mp hr'_eq).elim (by simpa using hh0) fun hpk ↦ (P.hasMap_X.2.pow k).ne_zero hpk
  let S_poly : Set (Polynomial (MvPolynomial (Fin n) K)) := { q | q ≠ 0 ∧ Polynomial.aeval r' q = 0 }
  have hS_ne : ∃ d : ℕ, ∃ q ∈ S_poly, q.natDegree = d := by
    have : Algebra.IsIntegral (MvPolynomial (Fin n) K) (AdjoinRoot P.f) := AdjoinRoot.isIntegral_of_monic P.monic_f
    obtain ⟨q, hqmon, hqr⟩ := (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin n) K) r).map
      (P.equivAwayAdjoinRoot.symm.toAlgHom.comp (IsScalarTower.toAlgHom (MvPolynomial (Fin n) K) (AdjoinRoot P.f) _))
    exact ⟨q.natDegree, q, ⟨hqmon.ne_zero, hqr⟩, rfl⟩
  obtain ⟨q_min, ⟨hq_ne, hq_ev⟩, hq_deg⟩ := Nat.find_spec hS_ne
  have hq_c0 : q_min.coeff 0 ≠ 0 := fun hc0 ↦ by
    obtain ⟨q₁, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hq₁_ne : q₁ ≠ 0 := right_ne_zero_of_mul hq_ne
    exact Nat.find_min hS_ne (by rw [← hq_deg, Polynomial.natDegree_X_mul hq₁_ne]; exact Nat.lt_succ_self _)
      ⟨q₁, ⟨hq₁_ne, (by simpa [map_mul] using hq_ev : r' = 0 ∨ _).resolve_left hr'0⟩, rfl⟩
  have hinfR : Infinite R := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    obtain ⟨m, k, hlt, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ π ^ n)
    wlog hmk : m < k generalizing m k; · exact this k m hlt.symm heq.symm (lt_of_le_of_ne (not_lt.mp hmk) hlt.symm)
    exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨π ^ (k - m - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hmk)]
      exact mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) (by rw [← pow_add, Nat.add_sub_cancel' hmk.le, heq, mul_one])⟩)
  let S_grid : Fin n → Set K := fun i ↦ Set.range fun y : R ↦ a i + algebraMap R K (d * y)
  obtain ⟨x_pt, hx_mem, hx_c0⟩ := exists_eval_ne_zero_of_infinite (S := S_grid) (fun i ↦
    Set.infinite_range_of_injective fun y₁ y₂ h ↦ mul_left_cancel₀ hd0 (hinj (by simpa using add_left_cancel h))) hq_c0
  choose y hy using hx_mem
  obtain ⟨s, hsF, hsG⟩ := exists_hensel_root_of_shifted hπ F₀ G₀ hF0_coeff hF1_coeff hG0_coeff y
  let t_pt := t₀ + algebraMap R K ((π * c₁ * b₁) * s)
  have hP_hasMap : letI : Algebra (MvPolynomial (Fin n) K) K := (MvPolynomial.eval x_pt).toAlgebra; P.HasMap t_pt := by
    let : Algebra (MvPolynomial (Fin n) K) K := (MvPolynomial.eval x_pt).toAlgebra
    have hx_eq : x_pt = fun i ↦ algebraMap R K (d * y i) + a i := funext fun i ↦ by rw [← hy i, add_comm]
    have hlift_ev (P₁ : Polynomial (MvPolynomial (Fin n) K)) (P₀ : Polynomial (MvPolynomial (Fin n) R))
        (hP : P₀.map (MvPolynomial.map (algebraMap R K)) = Polynomial.C (MvPolynomial.C (algebraMap R K π ^ N)) * P₁) :
        algebraMap R K π ^ N * ((P₁.map (MvPolynomial.eval fun i ↦ algebraMap R K (d * y i))).eval
          (algebraMap R K ((π * c₁ * b₁) * s))) =
          algebraMap R K ((P₀.map (MvPolynomial.eval fun i ↦ d * y i)).eval ((π * c₁ * b₁) * s)) := by
      have h1 := congrArg (fun P ↦ (P.map (MvPolynomial.eval fun i ↦ algebraMap R K (d * y i))).eval
        (algebraMap R K ((π * c₁ * b₁) * s))) hP
      rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
      rw [← h1, Polynomial.map_map, show (MvPolynomial.eval fun i ↦ algebraMap R K (d * y i)).comp
          (MvPolynomial.map (algebraMap R K)) = (algebraMap R K).comp (MvPolynomial.eval fun i ↦ d * y i) by ext i <;> simp,
        ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom]
    have hf_ev : (P.f.map (MvPolynomial.eval x_pt)).eval t_pt = 0 := by
      have h1 := hlift_ev f₁ F₀ hF₀; dsimp only [f₁] at h1
      rw [hev_shift, hsF, map_zero, ← hx_eq, add_comm] at h1
      exact (mul_eq_zero.mp h1).resolve_left hu
    have hg_ev : (P.g.map (MvPolynomial.eval x_pt)).eval t_pt ≠ 0 := fun hg ↦ by
      have h1 := hlift_ev g₁ G₀ hG₀; dsimp only [g₁] at h1
      rw [hev_shift, ← hx_eq, add_comm _ t₀] at h1
      dsimp only [t_pt] at hg
      rw [hg, mul_zero] at h1
      dsimp only [c₁, b₁, d] at h1
      rw [← map_zero (algebraMap R K)] at h1
      exact hinj.ne hsG h1.symm
    exact ⟨by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hf_ev,
      isUnit_iff_ne_zero.mpr (by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hg_ev)⟩
  let : Algebra (MvPolynomial (Fin n) K) K := (MvPolynomial.eval x_pt).toAlgebra
  let ptP : P.Ring →ₐ[MvPolynomial (Fin n) K] K := P.lift t_pt hP_hasMap
  let ptA : A →ₐ[K] K :=
    { (ptP.toRingHom.comp Pst.equivRing.toRingHom).comp (algebraMap A (Localization.Away g₀)) with
      commutes' := fun k ↦ by
        dsimp; rw [← IsScalarTower.algebraMap_apply K A _, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) _,
          Pst.equivRing.commutes, ptP.commutes]; exact MvPolynomial.eval_C k }
  let pt : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom ptA.toRingHom) ≫ hV.fromSpec
  have hpt_sec : pt ≫ f = 𝟙 (Spec (.of K)) := by
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    have h1 : φ₀ ≫ CommRingCat.ofHom ptA.toRingHom = 𝟙 (CommRingCat.of K) :=
      CommRingCat.hom_ext (RingHom.ext fun k ↦ ptA.commutes k)
    change Spec.map (φ₀ ≫ CommRingCat.ofHom ptA.toRingHom) = 𝟙 (Spec (.of K))
    rw [h1, Spec.map_id]
  refine ⟨pt (closedPoint K), hh₁U ?_, ⟨pt, hpt_sec⟩, rfl⟩
  change hV.fromSpec (Spec.map (CommRingCat.ofHom ptA.toRingHom) (closedPoint K)) ∈ X.basicOpen h₁
  change Spec.map (CommRingCat.ofHom ptA.toRingHom) (closedPoint K) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen h₁
  rw [hV.fromSpec_preimage_basicOpen]
  change h₁ ∉ Ideal.comap ptA.toRingHom (closedPoint K).asIdeal
  rw [show (closedPoint K).asIdeal = maximalIdeal K from rfl, maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, RingHom.mem_ker]
  intro hpt_h1
  have hr'_pt : ptP r' = 0 := by rw [← hr'_eq, map_mul, show ptP (Pst.equivRing h) = ptA.toRingHom h₁ from rfl, hpt_h1, zero_mul]
  have hq_pt := congrArg ptP hq_ev
  rw [map_zero, Polynomial.aeval_def,
    show ptP (Polynomial.eval₂ (algebraMap (MvPolynomial (Fin n) K) P.Ring) r' q_min) =
      ptP.toRingHom (Polynomial.eval₂ (algebraMap (MvPolynomial (Fin n) K) P.Ring) r' q_min) from rfl,
    Polynomial.hom_eval₂,
    show ptP.toRingHom.comp (algebraMap (MvPolynomial (Fin n) K) P.Ring) = MvPolynomial.eval x_pt from
      RingHom.ext fun q ↦ ptP.commutes q,
    ← Polynomial.eval_map, show ptP.toRingHom r' = ptP r' from rfl, hr'_pt, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map] at hq_pt
  exact hx_c0 hq_pt

include R in
/-- On any abelian variety `A` over the fraction field `K` of a henselian DVR `R`, the
`K`-rational points are Zariski dense in `A`. -/
theorem denseRange_ratPoints_abelianVariety (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    DenseRange fun a : { a : Spec (.of K) ⟶ A.toScheme // a ≫ A.toOver.hom = 𝟙 (Spec (.of K)) } ↦
      a.val (closedPoint K) :=
  denseRange_ratPoints_of_smooth_of_henselianDVR R A.toOver.hom A.zeroSection
    (by simpa only [Over.tensorUnit_hom] using (MonObj.one (X := A.toOver)).w)

end HenselianDVR

end Lib.AlgebraicGeometry.Neron.Existence
