module

public import Lib.HilbertModularForms.Geometry.Engine.RMHopfConv
import Lib.HilbertModularForms.Geometry.Engine.RMHopfFrobSub
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section
open TensorProduct
open Algebra.TensorProduct (map lmul' assoc lid rid)
namespace Lib.HilbertModularForms.Geometry.Engine

lemma rmHopf_local_finrank_mul_le {k S : Type} [Field k] [CommRing S] [Algebra k S]
    [FiniteDimensional k S]
    (H : FiniteCommHopfAlg k S) (p g n : ℕ) [Fact p.Prime] [CharP k p]
    (hn1 : 1 ≤ n) (hpow : rmHopfAugIdeal H ^ n = rmHopfAugIdeal H ^ (n + (g * p + 1)))
    (x : Fin g → S) (hx0 : ∀ i, H.counit (x i) = 0)
    (hbasis : LinearIndependent k
      (fun a : Fin g → Fin p ↦ ∏ i : Fin g, (rmHopfFrobQuotMap H p (x i)) ^ (a i : ℕ)) ∧
      Submodule.span k (Set.range
        (fun a : Fin g → Fin p ↦ ∏ i : Fin g, (rmHopfFrobQuotMap H p (x i)) ^ (a i : ℕ))) = ⊤) :
    Module.finrank k (Submodule.map (Ideal.Quotient.mkₐ k (rmHopfAugIdeal H ^ n)).toLinearMap
      (rmHopfFrobInvSubalg H p).toSubmodule) * p ^ g ≤
      Module.finrank k (S ⧸ rmHopfAugIdeal H ^ n) := by
  let I := rmHopfAugIdeal H ^ n
  let R := S ⧸ I
  let q₀ : S →ₐ[k] R := Ideal.Quotient.mkₐ k I
  let Q := rmHopfFrobQuot H p
  let π := rmHopfFrobQuotMap H p
  let L₀ := Submodule.map q₀.toLinearMap (rmHopfFrobInvSubalg H p).toSubmodule
  have hI_le : I ≤ rmHopfAugIdeal H := Ideal.pow_le_self (by omega)
  let εR : R →ₐ[k] k := Ideal.Quotient.liftₐ I H.counit fun s hs ↦ hI_le hs
  have hεR_q : εR.comp q₀ = H.counit := rfl
  -- Prove Δ_RQ : R →ₐ[k] R ⊗[k] Q factors through q₀
  let bQ : Module.Basis (Fin g → Fin p) k Q :=
    Module.Basis.mk hbasis.1 (le_of_eq hbasis.2.symm)
  let εQ : Q →ₐ[k] k := Ideal.Quotient.liftₐ (rmHopfFrobIdeal H p) H.counit (by
    have hmem : ∀ s ∈ rmHopfFrobIdeal H p, s ∈ RingHom.ker H.counit.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_pow]
      change (H.counit a) ^ p = 0
      rw [show H.counit a = 0 from ha, zero_pow (Nat.Prime.ne_zero Fact.out)]
    exact fun s hs ↦ hmem s hs)
  have hQ_ker : ∀ q : Q, εQ q = 0 → q ∈ ⨆ i : Fin g, Ideal.span {π (x i)} := by
    intro q hq
    have hq_span : q = ∑ a : Fin g → Fin p, bQ.repr q a • bQ a := (bQ.sum_repr q).symm
    have hεb : ∀ a : Fin g → Fin p, εQ (bQ a) = if a = 0 then 1 else 0 := by
      intro a
      rw [Module.Basis.mk_apply]
      rw [map_prod]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
        have hi0 : (a i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hxi : εQ (π (x i)) = 0 := hx0 i
        have hz : ∏ j : Fin g, εQ (π (x j) ^ (a j : ℕ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, hxi, zero_pow hi0])
        simp only [ha0, ite_false]
        exact hz
    have h0 : bQ.repr q 0 = 0 := by
      have := congrArg εQ hq_span
      rw [hq, map_sum] at this
      simp only [map_smul, hεb, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at this
      exact this.symm
    rw [hq_span]
    refine Ideal.sum_mem _ fun a _ ↦ ?_
    by_cases ha0 : a = 0
    · subst ha0; simp [h0]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
      have hmem : bQ a ∈ Ideal.span {π (x i)} := by
        have hi0 : (a i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        rw [Module.Basis.mk_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          show (a i : ℕ) = ((a i : ℕ) - 1) + 1 by omega, pow_succ']
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (le_iSup (fun j : Fin g ↦ Ideal.span {π (x j)}) i hmem)
  have hπ_pow : ∀ i : Fin g, (Ideal.span {π (x i)}) ^ p = ⊥ := by
    intro i
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    change π ((x i) ^ p) = 0
    change Ideal.Quotient.mkₐ k (rmHopfFrobIdeal H p) ((x i) ^ p) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨x i, hx0 i, rfl⟩
  have hQ_nil : (⨆ i : Fin g, Ideal.span {π (x i)}) ^ (g * p + 1) = ⊥ :=
    iSup_ideal_pow_eq_bot p g _ hπ_pow
  let incL : S →ₐ[k] S ⊗[k] S := Algebra.TensorProduct.includeLeft
  let incR : S →ₐ[k] S ⊗[k] S := Algebra.TensorProduct.includeRight
  have hcomul_aug : ∀ z ∈ rmHopfAugIdeal H,
      H.comul z ∈ Ideal.map incL.toRingHom (rmHopfAugIdeal H) ⊔ Ideal.map incR.toRingHom (rmHopfAugIdeal H) := by
    intro z hz
    have hw : ∀ w : S ⊗[k] S,
        w - (rid k k S (map (AlgHom.id k S) H.counit w)) ⊗ₜ[k] 1 ∈
          Ideal.map incR.toRingHom (rmHopfAugIdeal H) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        have hb : b - algebraMap k S (H.counit b) ∈ rmHopfAugIdeal H := by
          change H.counit (b - algebraMap k S (H.counit b)) = 0
          simp [AlgHom.commutes]
        have hrew : a ⊗ₜ[k] b - (H.counit b • a) ⊗ₜ[k] 1 =
            (a ⊗ₜ[k] 1) * incR.toRingHom (b - algebraMap k S (H.counit b)) := by
          change a ⊗ₜ[k] b - (H.counit b • a) ⊗ₜ[k] 1 =
            (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] (b - algebraMap k S (H.counit b)))
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tmul_sub,
            Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        have hm := Ideal.mul_mem_left _ (a ⊗ₜ[k] 1) (Ideal.mem_map_of_mem incR.toRingHom hb)
        rw [← hrew] at hm
        simpa [Algebra.TensorProduct.rid_tmul] using hm
      | add u v hu hv =>
        simpa [map_add, add_tmul, sub_add_sub_comm] using Ideal.add_mem _ hu hv
    have hzz := hw (H.comul z)
    have hcr : (rid k k S) (map (AlgHom.id k S) H.counit (H.comul z)) = z :=
      AlgHom.congr_fun H.counit_right z
    rw [hcr] at hzz
    have hz_left : z ⊗ₜ[k] (1 : S) ∈ Ideal.map incL.toRingHom (rmHopfAugIdeal H) :=
      Ideal.mem_map_of_mem incL.toRingHom hz
    have hz_sum := Ideal.add_mem _ (Ideal.mem_sup_right hzz) (Ideal.mem_sup_left hz_left)
    simpa [sub_add_cancel] using hz_sum
  have hpow_mono : ∀ {T : Type} [CommRing T] (A B : Ideal T) (m : ℕ), A ≤ B → A ^ m ≤ B ^ m := by
    intro T _ A B m hAB
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hAB
  let Δ_RQ : R →ₐ[k] R ⊗[k] Q :=
    Ideal.Quotient.liftₐ I ((map q₀ (AlgHom.id k Q)).comp (rmHopfComulQuot H p)) (by
      intro s hs
      have hs' : s ∈ rmHopfAugIdeal H ^ (n + (g * p + 1)) := hpow ▸ hs
      let JL := Ideal.map incL.toRingHom (rmHopfAugIdeal H)
      let JR := Ideal.map incR.toRingHom (rmHopfAugIdeal H)
      have hcom_le : rmHopfAugIdeal H ^ (n + (g * p + 1)) ≤
          Ideal.comap H.comul.toRingHom ((JL ⊔ JR) ^ (n + (g * p + 1))) := by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
        exact hpow_mono _ _ _ (Ideal.map_le_iff_le_comap.mpr hcomul_aug)
      have hsup : (JL ⊔ JR) ^ (n + (g * p + 1)) ≤ JL ^ n ⊔ JR ^ (g * p + 1) :=
        ideal_sup_pow_le JL JR n (g * p + 1)
      have hker : JL ^ n ⊔ JR ^ (g * p + 1) ≤
          RingHom.ker ((map q₀ π).toRingHom) := by
        refine sup_le ?_ ?_
        · rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
          intro a ha
          change (map q₀ π) (a ⊗ₜ[k] 1) = 0
          have ha0 : q₀ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
          simp [ha0]
        · rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
          intro a ha
          change (map q₀ π) (1 ⊗ₜ[k] a) = 0
          have haug : rmHopfAugIdeal H ^ (g * p + 1) ≤
              Ideal.comap π.toRingHom ((⨆ i : Fin g, Ideal.span {π (x i)}) ^ (g * p + 1)) := by
            rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
            refine hpow_mono _ _ _ (Ideal.map_le_iff_le_comap.mpr ?_)
            intro (z : S) (hz : z ∈ rmHopfAugIdeal H)
            exact hQ_ker (π z) hz
          have hπa : π a = 0 := Ideal.mem_bot.mp (by rw [← hQ_nil]; exact haug ha)
          simp [hπa]
      have hmem := hker (hsup (hcom_le hs'))
      change (map q₀ π) (H.comul s) = 0 at hmem
      have hcomp_q : (map q₀ (AlgHom.id k Q)).comp (map (AlgHom.id k S) π) = map q₀ π :=
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      change ((map q₀ (AlgHom.id k Q)).comp ((map (AlgHom.id k S) π).comp H.comul)) s = 0
      rw [← AlgHom.comp_assoc, hcomp_q]
      exact hmem)
  -- Now local argument in R ⊗[k] Q
  let x' : Fin g → R := fun i ↦ q₀ (x i)
  let y' : Fin g → R ⊗[k] Q := fun i ↦ Δ_RQ (x' i) - x' i ⊗ₜ[k] 1
  let f : (Fin g → Fin p) → R ⊗[k] Q := fun a ↦ ∏ i : Fin g, y' i ^ (a i : ℕ)
  let bRQ : Module.Basis (Fin g → Fin p) R (R ⊗[k] Q) := bQ.baseChange R
  let M : Matrix (Fin g → Fin p) (Fin g → Fin p) R := fun a b ↦ bRQ.repr (f a) b
  let πQ : R ⊗[k] Q →ₐ[k] Q := (lid k Q).toAlgHom.comp (map εR (AlgHom.id k Q))
  have hπQ_y : ∀ i, πQ (y' i) = π (x i) := by
    intro i
    have hx' : εR (x' i) = 0 := hx0 i
    have hcomp : πQ.comp ((map q₀ (AlgHom.id k Q)).comp (rmHopfComulQuot H p)) = π := by
      have hm1 : (map εR (AlgHom.id k Q)).comp (map q₀ (AlgHom.id k Q)) = map H.counit (AlgHom.id k Q) :=
        Algebra.TensorProduct.ext' fun a b ↦ by
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          rw [← AlgHom.comp_apply εR q₀, hεR_q]
      have hm2 : (lid k Q).toAlgHom.comp ((map H.counit (AlgHom.id k Q)).comp
          (map (AlgHom.id k S) π)) =
          π.comp ((lid k S).toAlgHom.comp (map H.counit (AlgHom.id k S))) :=
        Algebra.TensorProduct.ext' fun a b ↦ by
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          change (H.counit a) • π b = π ((H.counit a) • b)
          rw [map_smul]
      have hcq : rmHopfComulQuot H p = (map (AlgHom.id k S) π).comp H.comul := rfl
      calc πQ.comp ((map q₀ (AlgHom.id k Q)).comp (rmHopfComulQuot H p))
          = (((lid k Q).toAlgHom.comp ((map εR (AlgHom.id k Q)).comp (map q₀ (AlgHom.id k Q)))).comp
              (map (AlgHom.id k S) π)).comp H.comul := by
            rw [hcq]; simp only [πQ, AlgHom.comp_assoc]
        _ = ((lid k Q).toAlgHom.comp ((map H.counit (AlgHom.id k Q)).comp
              (map (AlgHom.id k S) π))).comp H.comul := by
            rw [hm1]; simp only [AlgHom.comp_assoc]
        _ = π.comp (((lid k S).toAlgHom.comp (map H.counit (AlgHom.id k S))).comp H.comul) := by
            rw [hm2, AlgHom.comp_assoc]
        _ = π := by rw [AlgHom.comp_assoc (lid k S).toAlgHom, H.counit_left, AlgHom.comp_id]
    have h1 : πQ (Δ_RQ (x' i)) = π (x i) := by
      change πQ (((map q₀ (AlgHom.id k Q)).comp (rmHopfComulQuot H p)) (x i)) = π (x i)
      rw [← AlgHom.comp_apply πQ, hcomp]
    simp only [y', map_sub, h1, πQ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      map_one, hx', TensorProduct.zero_tmul, map_zero, sub_zero]
  have hM_map : M.map εR.toRingHom = 1 := by
    ext a b
    have hπf : πQ (f a) = bQ a := by
      rw [Module.Basis.mk_apply]
      simp only [f, map_prod, map_pow, hπQ_y]; rfl
    have hrepr : εR (bRQ.repr (f a) b) = bQ.repr (πQ (f a)) b := by
      have hsum : f a = ∑ c, bRQ.repr (f a) c • bRQ c := (bRQ.sum_repr (f a)).symm
      have hπsum := congrArg πQ hsum
      have hπc : ∀ c, πQ (bRQ.repr (f a) c • bRQ c) = εR (bRQ.repr (f a) c) • bQ c := by
        intro c
        rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply,
          Module.Basis.baseChange_apply]
        simp [πQ, Algebra.smul_def]
      rw [map_sum] at hπsum
      simp_rw [hπc] at hπsum
      have h2 : ∑ c, εR (bRQ.repr (f a) c) • bQ c = ∑ c, bQ.repr (πQ (f a)) c • bQ c := by
        rw [← hπsum, bQ.sum_repr]
      have hzero : ∑ c, (εR (bRQ.repr (f a) c) - bQ.repr (πQ (f a)) c) • bQ c = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]
      exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp bQ.linearIndependent) _ hzero b)
    rw [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrepr, hπf,
      Module.Basis.repr_self, Matrix.one_apply]
    simp [Finsupp.single_apply]
  have hdet : IsUnit M.det := by
    have hεdet : εR M.det = 1 := by
      rw [show εR M.det = εR.toRingHom M.det from rfl, RingHom.map_det]
      change (M.map εR.toRingHom).det = 1
      rw [hM_map, Matrix.det_one]
    let z := 1 - M.det
    have hz0 : εR z = 0 := by simp [z, hεdet]
    have hzpow : z ^ n = 0 := by
      obtain ⟨s, hs_eq⟩ := Ideal.Quotient.mkₐ_surjective k I z
      have hs : s ∈ rmHopfAugIdeal H := by
        change H.counit s = 0
        rw [← hεR_q, AlgHom.comp_apply]
        simpa [q₀, hs_eq] using hz0
      rw [← hs_eq, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hs n)
    refine isUnit_iff_exists_inv.mpr ⟨∑ j ∈ Finset.range n, z ^ j, ?_⟩
    calc M.det * ∑ j ∈ Finset.range n, z ^ j
        = -((z - 1) * ∑ j ∈ Finset.range n, z ^ j) := by simp only [z]; ring
      _ = -(z ^ n - 1) := by rw [mul_geom_sum]
      _ = 1 := by rw [hzpow]; ring
  have hf_indep : LinearIndependent R f := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    obtain ⟨M', hMM'⟩ := (M.isUnit_iff_isUnit_det.mpr hdet).exists_right_inv
    have hvec : Matrix.vecMul r M = 0 := by
      ext b
      have h1 := congrArg (fun z ↦ bRQ.repr z b) hr
      simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      simpa [Matrix.vecMul, dotProduct, M, smul_eq_mul] using h1
    have hvec2 := congrArg (fun v ↦ Matrix.vecMul v M') hvec
    rw [Matrix.vecMul_vecMul, hMM', Matrix.vecMul_one, Matrix.zero_vecMul] at hvec2
    exact fun a ↦ congrFun hvec2 a
  let Φ : ((Fin g → Fin p) → L₀) →ₗ[k] R :=
    { toFun := fun l ↦ ∑ b, (l b : R) * ∏ i : Fin g, x' i ^ (b i : ℕ)
      map_add' := fun l₁ l₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c l ↦ by
        simp [Algebra.smul_def, Finset.mul_sum, mul_assoc, mul_left_comm] }
  have hΦ_inj : Function.Injective Φ := by
    classical
    rw [injective_iff_map_eq_zero]
    intro l hl
    by_contra hl0
    let S_supp := Finset.univ.filter (fun b : Fin g → Fin p ↦ l b ≠ 0)
    have hex_ne : ∃ b, l b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hl0 (funext hall)
    obtain ⟨b₀, hb₀⟩ := hex_ne
    have hS : S_supp.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
    let deg : (Fin g → Fin p) → ℕ := fun b ↦ ∑ i : Fin g, (b i : ℕ)
    obtain ⟨a, haS, ha_max⟩ := S_supp.exists_max_image deg hS
    have hla : l a ≠ 0 := (Finset.mem_filter.mp haS).2
    have hΔl : ∀ b, Δ_RQ (l b : R) = (l b : R) ⊗ₜ[k] 1 := by
      intro b
      obtain ⟨h, hh, hqh⟩ := (l b).2
      rw [← hqh]
      have this := congrArg (map q₀ (AlgHom.id k Q)) (show rmHopfComulQuot H p h = h ⊗ₜ[k] 1 from hh)
      change Δ_RQ (q₀ h) = q₀ h ⊗ₜ[k] 1
      exact this.trans (by simp [Algebra.TensorProduct.map_tmul])
    let coeff : (Fin g → Fin p) → (Fin g → Fin p) → Fin g → R := fun b c i ↦
      if (c i : ℕ) ≤ (b i : ℕ) then ((b i : ℕ).choose (c i : ℕ) : R) * x' i ^ ((b i : ℕ) - (c i : ℕ)) else 0
    have hexp : ∀ b : Fin g → Fin p,
        (∏ i : Fin g, Δ_RQ (x' i) ^ (b i : ℕ)) = ∑ c : Fin g → Fin p, (∏ i, coeff b c i) • f c := by
      intro b
      have hfactor : ∀ i : Fin g,
          Δ_RQ (x' i) ^ (b i : ℕ) = ∑ j : Fin p, coeff b (fun _ ↦ j) i • y' i ^ (j : ℕ) := by
        intro i
        have hxy : Δ_RQ (x' i) = y' i + algebraMap R (R ⊗[k] Q) (x' i) := by
          simp [y', Algebra.TensorProduct.algebraMap_apply]
        rw [hxy, add_pow]
        let term : ℕ → R ⊗[k] Q := fun j ↦
          (if j ≤ (b i : ℕ) then ((b i : ℕ).choose j : R) * x' i ^ ((b i : ℕ) - j) else 0) • y' i ^ j
        have hL : ∑ j ∈ Finset.range ((b i : ℕ) + 1),
            y' i ^ j * algebraMap R (R ⊗[k] Q) (x' i) ^ ((b i : ℕ) - j) *
              ↑((b i : ℕ).choose j) = ∑ j ∈ Finset.range ((b i : ℕ) + 1), term j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjb : j ≤ (b i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [term, hjb, ite_true, Algebra.smul_def, map_mul, map_natCast, map_pow]
          ring
        have hR : (∑ j : Fin p, coeff b (fun _ ↦ j) i • y' i ^ (j : ℕ)) =
            ∑ j ∈ Finset.range p, if _ : j < p then term j else 0 := by
          have hc : (∑ j : Fin p, coeff b (fun _ ↦ j) i • y' i ^ (j : ℕ)) =
              ∑ j : Fin p, term j :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hjb : (j : ℕ) ≤ (b i : ℕ) <;> simp only [term, coeff, hjb, ite_true, ite_false]
          rw [hc, Finset.sum_fin_eq_sum_range]
        rw [hL, hR]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (b i).isLt)) ?_ |>.trans ?_
        · intro j hj hjn
          have hnot : ¬ j ≤ (b i : ℕ) := by rw [Finset.mem_range] at hjn; omega
          simp [term, hnot]
        · exact Finset.sum_congr rfl fun j hj ↦ by
            have hjp : j < p := Finset.mem_range.mp hj
            simp only [hjp, dite_true]
      simp_rw [hfactor, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [f, Algebra.smul_def, map_prod, Finset.prod_mul_distrib]
      rfl
    have hΔ0 := congrArg Δ_RQ hl
    dsimp [Φ] at hΔ0
    rw [map_zero, map_sum] at hΔ0
    have hsum_f : (∑ c : Fin g → Fin p, (∑ b : Fin g → Fin p, (l b : R) * ∏ i, coeff b c i) • f c) = 0 := by
      calc (∑ c : Fin g → Fin p, (∑ b : Fin g → Fin p, (l b : R) * ∏ i, coeff b c i) • f c)
          = ∑ b : Fin g → Fin p, ∑ c : Fin g → Fin p, ((l b : R) * ∏ i, coeff b c i) • f c := by
            simp_rw [Finset.sum_smul]; exact Finset.sum_comm
        _ = ∑ b : Fin g → Fin p, (l b : R) • ∑ c : Fin g → Fin p, (∏ i, coeff b c i) • f c := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [mul_smul]
        _ = ∑ b : Fin g → Fin p, Δ_RQ (l b : R) * ∏ i : Fin g, Δ_RQ (x' i) ^ (b i : ℕ) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← hexp b, hΔl b, Algebra.smul_def]
            congr 1
        _ = 0 := by simpa [map_mul, map_prod, map_pow] using hΔ0
    have hca := (Fintype.linearIndependent_iff.mp hf_indep) _ hsum_f a
    have hterm : ∀ b : Fin g → Fin p,
        (l b : R) * ∏ i, coeff b a i = if b = a then (l a : R) else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba
        have h1 : (∏ i : Fin g, coeff b b i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by simp [coeff]
        simp [h1]
      · simp only [hba, ite_false]
        by_cases hlb : l b = 0
        · simp [hlb]
        · have hbS : b ∈ S_supp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlb⟩
          have hdeg : deg b ≤ deg a := ha_max b hbS
          have hex : ∃ i : Fin g, ¬ ((a i : ℕ) ≤ (b i : ℕ)) := by
            by_contra hle
            push Not at hle
            have heq : ∀ i ∈ Finset.univ, (a i : ℕ) = (b i : ℕ) :=
              (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp
                (le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) hdeg)
            exact hba (funext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
          obtain ⟨i, hi⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [coeff, hi, ite_false]), mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hca
    exact hla (Subtype.ext hca)
  have : Module.Finite k R := Module.Finite.of_surjective q₀.toLinearMap (Ideal.Quotient.mkₐ_surjective k I)
  have hfin := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm] at hfin
  exact hfin

end Lib.HilbertModularForms.Geometry.Engine
