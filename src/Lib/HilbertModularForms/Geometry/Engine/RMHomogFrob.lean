module

public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedOpenFamily
public import Lib.Shimura.ThetaNormality.NormalGeneration
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

def RMPicSqZeroBound [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    (x₀ : Spec (.of k) ⟶ Xsh.U_sh.toScheme)
    (B B' : Type) [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [IsLocalRing B'] [FiniteDimensional k B] [FiniteDimensional k B']
    (φ : B →ₐ[k] B'), Function.Surjective φ →
    (∀ a b : B, φ a = 0 → φ b = 0 → a * b = 0) →
    Module.finrank k (RingHom.ker φ.toRingHom) = 1 →
    ∀ (fB : Spec (.of B) ⟶ Spec (.of k)),
      fB ≫ x₀ = Spec.map (CommRingCat.ofHom (algebraMap k B)) ≫ x₀ →
      let A_B := (Over.pullback (fB ≫ x₀)).obj Xsh.A_U
      let A_B' := (Over.pullback (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ fB ≫ x₀)).obj Xsh.A_U
      let ιφ : A_B'.left ⟶ A_B.left :=
        pullback.map _ _ _ _ (𝟙 Xsh.A_U.left) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
          (by simp) (by simp)
      let toFam : A_B.left ⟶ Xsh.A_U.left :=
        ((Over.mapPullbackAdj (fB ≫ x₀)).counit.app Xsh.A_U).left
      ∀ L : New.Pic A_B.left,
        2 • L = 0 →
        L.pull ιφ = 0 →
        ∃ y : 𝟙_ (Over (Spec (.of B))) ⟶ A_B,
          (2 : ℕ) • y = 0 ∧
          (Xsh.N_U.pull toFam).picClass.pairing
            (SemiCartesianMonoidalCategory.toUnit A_B ≫ y) (𝟙 A_B) = L



lemma xsh_exists_homogenization {ι R : Type*} {N : ℕ} [CommRing R]
    {F0 : MvPolynomial ι R} (hF : F0.IsHomogeneous 1) (P0 : MvPolynomial ι R) (hP : P0.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] (φ : MvPolynomial ι R →ₐ[R] A),
        φ F0 = 1 → φ G = φ P0 := by
  let G : MvPolynomial ι R :=
    ∑ n ∈ Finset.range (P0.totalDegree + 1), F0 ^ (N - n) * MvPolynomial.homogeneousComponent n P0
  refine ⟨G, MvPolynomial.IsHomogeneous.sum _ _ N fun n hn ↦ ?_, fun φ hφ ↦ ?_⟩
  · have h_le : n ≤ N := (Finset.mem_range_succ_iff.1 hn).trans hP
    simpa [h_le] using (hF.pow (N - n)).mul (P0.homogeneousComponent_isHomogeneous n)
  · have h_sub : G - P0 =
        ∑ n ∈ Finset.range (P0.totalDegree + 1),
          (F0 ^ (N - n) - 1) * MvPolynomial.homogeneousComponent n P0 := by
      simp only [G, sub_mul, one_mul, Finset.sum_sub_distrib, MvPolynomial.sum_homogeneousComponent]
    have hdvd : F0 - 1 ∣ G - P0 := h_sub ▸
      Finset.dvd_sum fun n _ ↦ (sub_one_dvd_pow_sub_one F0 (N - n)).mul_right _
    simpa [hφ, sub_eq_zero] using map_dvd φ hdvd

lemma xsh_eventually_mem_formSpan_of_mul {k F0 : Type*} {ι : Type} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommRing F0] [Algebra k F0] (x : ι → F0) {r0 : ι} (hr0 : x r0 = 1) :
    ∀ᶠ D : ℕ in Filter.atTop, ∀ f : F0,
      (∀ j : ι, f * x j ∈ formSpan k x (D + 1)) → f ∈ formSpan k x D := by
  let T : ℕ → Submodule k F0 := formSpan k x
  let φ : MvPolynomial ι k →ₐ[k] Polynomial F0 := MvPolynomial.aeval fun i ↦ Polynomial.X * .C (x i)
  have φ_mul_X (p : MvPolynomial ι k) (j : ι) :
      φ (p * MvPolynomial.X j) = φ p * Polynomial.X * .C (x j) := by simp [φ, mul_assoc]
  let I (c : ℕ) : Ideal (MvPolynomial ι k) :=
    { carrier := {p | ∀ n : ℕ,
        (∀ i : ι, (φ p).coeff n * x i ∈ T n) ∧ (c < n → (φ p).coeff n ∈ T (n - 1))}
      add_mem' := by simp_all [add_mul, add_mem]
      zero_mem' := by simp
      smul_mem' q p hp := by
        induction q using MvPolynomial.induction_on with
        | C a => simp_all [Submodule.smul_mem, p.C_mul']
        | add q q' hq hq' => simp_all [add_mul, add_mem]
        | mul_X q j hq =>
          intro n; rw [smul_eq_mul, mul_right_comm, φ_mul_X, Polynomial.coeff_mul_C]
          rcases n with _ | n
          · simp
          · rw [Polynomial.coeff_mul_X]
            exact ⟨fun i ↦ Submodule.mul_mem_mul ((hq n).1 j) (Submodule.subset_span ⟨i, rfl⟩),
              fun _ ↦ (hq n).1 j⟩ }
  let I' : ℕ →o Ideal (MvPolynomial ι k) :=
    ⟨I, fun c c' hcc' p hp n ↦ ⟨(hp n).1, fun hn ↦ (hp n).2 (hcc'.trans_lt hn)⟩⟩
  obtain ⟨c, hc⟩ := WellFoundedGT.monotone_chain_condition I'
  filter_upwards [Filter.eventually_ge_atTop c] with D hD f hf
  obtain ⟨p, hp_homog, hp_val⟩ : ∃ p : MvPolynomial ι k, p.IsHomogeneous (D + 1) ∧ MvPolynomial.aeval x p = f :=
    (map_homogeneousSubmodule_eq_formSpan k x (D + 1)).ge (by simpa [hr0] using hf r0)
  have hp : φ p = .X ^ (D + 1) * algebraMap F0 (Polynomial F0) f := by
    rw [← hp_val, ← p.aeval_algebraMap_apply (Polynomial F0)]; exact hp_homog.eval₂_const_mul ..
  have hp_mem : p ∈ I' (D + 1) := fun n ↦ by obtain rfl | hn := eq_or_ne n (D + 1) <;> simp [*, T]
  rw [← hc (D + 1) (by lia)] at hp_mem
  simpa [hp] using (hp_mem (D + 1)).2 (by lia)

lemma xsh_eventually_mem_formSpan_of_mul_pow {k F0 : Type*} {ι : Type} [CommRing k]
    [IsNoetherianRing k] [Finite ι] [CommRing F0] [Algebra k F0] (x : ι → F0) {r0 : ι} (hr0 : x r0 = 1) :
    ∀ᶠ D : ℕ in Filter.atTop, ∀ f : F0,
      (∀ i : ι, ∃ N : ℕ, f * x i ^ N ∈ formSpan k x (D + N)) → f ∈ formSpan k x D := by
  classical
  have mul_succ (j : ι) {D : ℕ} {f : F0} (hf : f ∈ formSpan k x D) : f * x j ∈ formSpan k x (D + 1) := by
    obtain ⟨P, hP, rfl⟩ := (map_homogeneousSubmodule_eq_formSpan k x D).symm.le hf
    exact (map_homogeneousSubmodule_eq_formSpan k x (D + 1)).le
      ⟨P * MvPolynomial.X j, hP.mul (MvPolynomial.isHomogeneous_X k j), by simp⟩
  obtain ⟨c, cancel⟩ := Filter.eventually_atTop.1 (xsh_eventually_mem_formSpan_of_mul (k := k) x hr0)
  refine Filter.eventually_atTop.2 ⟨c, fun D hD f hf ↦ ?_⟩
  choose N hN using hf
  induction N using WellFoundedLT.induction generalizing D f with | ind N ih
  refine cancel D hD f fun j ↦ ?_
  rcases h_exp : N j with _ | n
  · simpa [h_exp] using mul_succ j (hN j)
  · refine ih (Function.update N j n) (update_lt_self_iff.2 (by lia)) (D + 1) (by lia) (f * x j) fun i ↦ ?_
    obtain rfl | hij := eq_or_ne i j
    · rw [Function.update_self, mul_assoc, ← pow_succ', add_right_comm, add_assoc, ← h_exp]; exact hN i
    · rw [Function.update_of_ne hij, mul_right_comm, add_right_comm]
      exact mul_succ j (hN i)

lemma xsh_eventually_span_coordSection {k F0 ι : Type} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [Field F0] {A : Over (Spec (.of F0))} [IsIntegral A.left] {N : LineBundle A.left ι}
    (A' : Over (Spec (.of k))) (hN : N.IsProjEmbedding A.hom) {p : A'.left ⟶ A.left}
    {b : Spec (.of k) ⟶ Spec (.of F0)} (h_pb : IsPullback p A'.hom A.hom b) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ h : ((N.pull p).pow m).IsLinearSystem,
      Submodule.span k (Set.range (coordSection h)) = ⊤ := by
  let η0 : A.left := genericPoint A.left
  let ζ : Spec (A.left.residueField η0) ⟶ A.left := A.left.fromSpecResidueField η0
  have : IsDominant ζ := ⟨by simp [DenseRange, ζ, η0, dense_iff_closure_eq, Scheme.range_fromSpecResidueField]⟩
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  have : IsAffineHom p := MorphismProperty.of_isPullback h_pb.flip inferInstance
  have : Flat p := MorphismProperty.of_isPullback h_pb.flip inferInstance
  obtain ⟨B, φ, ξ, hξ : IsPullback ξ (Spec.map φ) p ζ⟩ := exists_isPullback_SpecMap p ζ
  have : IsSchemeTheoreticallyDominant ξ := by rw [← hξ.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact ξ := MorphismProperty.of_isPullback hξ.flip inferInstance
  obtain ⟨i, hζi⟩ := N.exists_landsIn ζ
  have hi : LandsIn ξ ((N.pull p).opens i) := by change LandsIn (ξ ≫ p) (N.opens i); simpa only [hξ.w] using hζi.comp _
  have hx (j : ι) : (N.pull p).transition i j B ξ = φ (N.transition i j _ ζ) :=
    (congrArg (N.transition i j B) hξ.w).trans (hN.isLinearSystem.isRegularOn_transition i j φ ζ hζi)
  have h_coord (j : ι) : (N.pull p).transition i j B ξ = 0 ∨ IsUnit ((N.pull p).transition i j B ξ) := by
    by_cases h_zero : N.transition i j _ ζ = 0
    · exact Or.inl (by rw [hx, h_zero, map_zero])
    · exact Or.inr (by simpa only [hx] using (Ne.isUnit h_zero).map φ.hom)
  have hL := hN.of_isPullback h_pb
  let _ : Algebra k B := (Spec.preimage (ξ ≫ A'.hom)).hom.toAlgebra
  let x (j : ι) : B := (N.pull p).transition i j B ξ
  filter_upwards [xsh_eventually_mem_formSpan_of_mul_pow (k := k) x (transition_self _ _ _ _ hi)] with m h_sat h
  let ev : ((N.pull p).pow m).H0 k →ₗ[k] B :=
    { toFun s := (s : (Fin m → ι) → PointFn A'.left) (fun _ ↦ i) B ξ
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have ev_inj : Function.Injective ev := (injective_iff_map_eq_zero _).2 fun s hs ↦ by
    obtain ⟨s0, ⟨s_reg, s_glue⟩, _⟩ := s
    refine H0_ext fun {c} h_reg h_zero ↦ h_reg.ext_of_dominant_of_isOpenCover ξ h_zero isOpenCover_top fun _ C u hu _ ↦ ?_
    obtain ⟨χ, rfl⟩ := Spec.map_surjective u
    change s0 c C (Spec.map χ ≫ ξ) = 0
    rw [s_glue c (fun _ ↦ i) C _ hu ((landsIn_iInf _).2 fun _ ↦ hi.comp _),
      s_reg _ χ ξ ((landsIn_iInf ξ).2 fun _ ↦ hi),
      show s0 (fun _ ↦ i) B ξ = 0 from hs, map_zero, mul_zero]
  have h_span_eval : Submodule.span k (Set.range fun c ↦ (coordSection (R := k) h c).val (fun _ ↦ i) B ξ) = formSpan k x m := by
    have h_eval (c : Fin m → ι) : (coordSection (R := k) h c).val (fun _ ↦ i) B ξ = ∏ a : Fin m, x (c a) := by
      change ((N.pull p).pow m).transition (fun _ ↦ i) c B ξ = ∏ a : Fin m, x (c a)
      simp [LineBundle.pow, x]
    have h_prod_mem : ∀ (m' : ℕ) (d : ι →₀ ℕ), d.sum (fun _ n ↦ n) = m' →
        (d.prod fun a n ↦ x a ^ n) ∈ Submodule.span k (Set.range fun c : Fin m' → ι ↦ ∏ b : Fin m', x (c b)) := by
      intro m'
      induction m' with
      | zero =>
        intro d hd
        have hd0 : d = 0 := Finsupp.ext fun a ↦ Nat.eq_zero_of_le_zero <| by
          by_cases ha : a ∈ d.support
          · exact ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha).trans hd.le)
          · simp [Finsupp.notMem_support_iff.mp ha]
        subst hd0
        exact Submodule.subset_span ⟨Fin.elim0, by simp [Fin.prod_univ_zero]⟩
      | succ m' ih =>
        intro d hd
        have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
        let d' : ι →₀ ℕ := d - Finsupp.single j 1
        have hdj : 1 ≤ d j := Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        have hd'_add : d' + Finsupp.single j 1 = d := Finsupp.ext fun a ↦ by
          obtain rfl | ha := eq_or_ne a j
          · simp [d']; omega
          · simp [d', ha]
        have hd'_sum : d'.sum (fun _ n ↦ n) = m' := by
          have hsum := Finsupp.sum_add_index' (f := d') (g := Finsupp.single j 1)
            (h := fun _ n ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
          rw [hd'_add, hd, Finsupp.sum_single_index rfl] at hsum
          omega
        have h_prod_eq : (d.prod fun a n ↦ x a ^ n) = (d'.prod fun a n ↦ x a ^ n) * x j := by
          rw [← hd'_add, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          have hsing : (Finsupp.single j 1).prod (fun a n ↦ x a ^ n) = x j ^ 1 :=
            Finsupp.prod_single_index (pow_zero _)
          rw [hsing, pow_one]
        rw [h_prod_eq]
        have ih_mem := ih d' hd'_sum
        refine Submodule.span_induction ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
          (fun a u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu) ih_mem
        rintro _ ⟨c, rfl⟩
        exact Submodule.subset_span ⟨Fin.snoc c j, by simp [Fin.prod_univ_castSucc]⟩
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun c ↦ ?_)) fun f hf ↦ ?_
    · rw [h_eval c]
      refine (map_homogeneousSubmodule_eq_formSpan k x m).le ⟨∏ a : Fin m, MvPolynomial.X (c a), ?_, by simp⟩
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun a ↦ MvPolynomial.X (c a)) (fun _ ↦ 1)
        fun a _ ↦ MvPolynomial.isHomogeneous_X k (c a)
    · obtain ⟨P, hP, rfl⟩ := (map_homogeneousSubmodule_eq_formSpan k x m).symm.le hf
      rw [P.as_sum, map_sum]
      refine Submodule.sum_mem _ fun d hd ↦ ?_
      change MvPolynomial.aeval x (MvPolynomial.monomial d (P.coeff d)) ∈ _
      rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ ?_
      have hdeg : d.sum (fun _ n ↦ n) = m := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
          hP (MvPolynomial.mem_support_iff.mp hd)
      have hmem := h_prod_mem m d hdeg
      have h_sub : Submodule.span k (Set.range fun c : Fin m → ι ↦ ∏ b : Fin m, x (c b)) ≤
          Submodule.span k (Set.range fun c ↦ (coordSection (R := k) h c).val (fun _ ↦ i) B ξ) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr fun c ↦
          Submodule.subset_span ⟨c, h_eval c⟩)
      exact h_sub hmem
  have h_forms : formSpan k x m ≤ Submodule.span k (ev '' Set.range (coordSection h)) := by
    rw [← Set.range_comp']; exact h_span_eval.ge
  refine Submodule.eq_top_iff'.2 fun ⟨t, ht, _⟩ ↦ ?_
  suffices h_form : t (fun _ ↦ i) B ξ ∈ formSpan k x m from
    (Submodule.apply_mem_span_image_iff_mem_span ev_inj).1 (h_forms h_form)
  refine h_sat _ fun j ↦ ?_
  rcases h_coord j with h_zero | hx_unit
  · refine ⟨1, ?_⟩
    have hx_j : x j = 0 := h_zero
    change t (fun _ ↦ i) B ξ * x j ^ 1 ∈ formSpan k x (m + 1)
    rw [pow_one, hx_j, mul_zero]
    exact zero_mem _
  have hj : LandsIn ξ ((N.pull p).opens j) :=
    ((hL.isLinearSystem.isHomogeneousCoords_transition hi).landsIn_iff_isUnit j).mpr hx_unit
  obtain ⟨-, ψ, ψ_surj, -, ψ_ev⟩ := hL.exists_affine_chart j
  obtain ⟨P0, hP⟩ := ψ_surj.exists.1 ((ht.1 fun _ ↦ j).mono le_iInf_const).exists_ofSection
  let y : ι → B := fun l ↦ (N.pull p).transition j l B ξ
  have ht_i : t (fun _ ↦ i) B ξ = x j ^ m * MvPolynomial.aeval y P0 := by
    have h_alg : (Spec.preimage (ξ ≫ A'.hom)).hom = algebraMap k B := rfl
    rw [ht.2 _ (fun _ ↦ j) B ξ ((landsIn_iInf ξ).2 fun _ ↦ hi) ((landsIn_iInf ξ).2 fun _ ↦ hj),
      ← hP B ξ hj, ψ_ev hj P0, MvPolynomial.aeval_def, ← h_alg, MvPolynomial.coe_eval₂Hom]
    simp [LineBundle.pow, x, y]
  have h_cocycle : x = fun l ↦ x j * y l := funext fun l ↦ (hL.isLinearSystem.isSection l).right i j B ξ hi hj
  obtain ⟨Q, hQ, hQP⟩ := xsh_exists_homogenization (MvPolynomial.isHomogeneous_X k j) P0 le_add_self
  have hQ_val : MvPolynomial.aeval x Q = t (fun _ ↦ i) B ξ * x j ^ P0.totalDegree :=
    calc MvPolynomial.aeval x Q = MvPolynomial.aeval (fun l ↦ x j * y l) Q := by rw [← h_cocycle]
      _ = x j ^ (m + P0.totalDegree) * MvPolynomial.aeval y Q := hQ.eval₂_const_mul _ y (x j)
      _ = t (fun _ ↦ i) B ξ * x j ^ P0.totalDegree := by
        rw [hQP (MvPolynomial.aeval y) (by simpa [y] using transition_self _ _ _ _ hj),
          ht_i, pow_add, mul_right_comm]
  exact ⟨P0.totalDegree, (map_homogeneousSubmodule_eq_formSpan k x _).le ⟨Q, hQ, hQ_val⟩⟩

def xshPowRingHom (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0) : R →+* R where
  toFun a := a ^ p
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' a b := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hp.out.pos),
      tsub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Finset.sum_eq_zero, add_zero, add_comm]
    intro k hk
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (Finset.ne_of_mem_erase hk)
      (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
    rw [hm, Nat.cast_mul, hR, zero_mul, mul_zero]

noncomputable def xshFrobeniusHom (X : Scheme.{0}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c :=
    { app U := CommRingCat.ofHom (xshPowRingHom Γ(X, U.unop) p (by
        simpa using congr(X.presheaf.map (homOfLE le_top).op $hX)))
      naturality U V g := by
        ext s; change (X.presheaf.map g s) ^ p = X.presheaf.map g (s ^ p)
        exact (map_pow _ _ _).symm }

def xshFrobenius (X : Scheme.{0}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) : X ⟶ X where
  toHom := xshFrobeniusHom X p hX
  prop x := ⟨fun y hy ↦ by
    obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq y
    have h_eq : ((xshFrobeniusHom X p hX).stalkMap x).hom (X.presheaf.germ U x hxU s) =
        (X.presheaf.germ U x hxU s) ^ p := by
      refine (PresheafedSpace.stalkMap_germ_apply (xshFrobeniusHom X p hX) U x hxU s).trans ?_
      change X.presheaf.germ U x hxU (s ^ p) = (X.presheaf.germ U x hxU s) ^ p
      exact map_pow _ _ _
    exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).1 (h_eq ▸ hy)⟩

lemma xsh_frob_natCast_eq_zero_of_over {k : Type} {l : ℕ} [Field k] [CharP k l]
    {B : CommRingCat} (s : Spec B ⟶ Spec (.of k)) : (l : B) = 0 := by
  rw [← map_natCast (Spec.preimage s).hom, CharP.cast_eq_zero k l, map_zero]

lemma xsh_over_charP {k : Type} {l : ℕ} [Field k] [CharP k l]
    (X : Over (Spec (.of k))) : (l : Γ(X.left, ⊤)) = 0 := by
  rw [← map_natCast (X.hom.appTop).hom, ← map_natCast ((Scheme.ΓSpecIso (.of k)).inv).hom,
    CharP.cast_eq_zero k l, map_zero, map_zero]

lemma xsh_frobenius_naturality {X Y : Scheme.{0}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (f : X ⟶ Y) :
    xshFrobenius X p hX ≫ f = f ≫ xshFrobenius Y p hY := by
  refine Scheme.Hom.ext (by rw [Scheme.Hom.comp_base, Scheme.Hom.comp_base]; rfl) fun U ↦ ?_
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.comp_appLE, Scheme.Hom.comp_appLE, Scheme.Hom.app_eq_appLE (f := xshFrobenius Y p hY)]
  ext s
  have h1 : ∀ {U' V' : X.Opens} (e : V' ≤ xshFrobenius X p hX ⁻¹ᵁ U') (t : Γ(X, U')),
      (xshFrobenius X p hX).appLE U' V' e t = X.presheaf.map (homOfLE e).op t ^ p := fun e t ↦ by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    change X.presheaf.map (homOfLE e).op (t ^ p) = _
    exact map_pow _ _ _
  have h2 : ∀ {U' V' : Y.Opens} (e : V' ≤ xshFrobenius Y p hY ⁻¹ᵁ U') (t : Γ(Y, U')),
      (xshFrobenius Y p hY).appLE U' V' e t = Y.presheaf.map (homOfLE e).op t ^ p := fun e t ↦ by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    change Y.presheaf.map (homOfLE e).op (t ^ p) = _
    exact map_pow _ _ _
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, h2, map_pow]
  exact (h1 _ _).trans (congrArg (· ^ p) congr(($(f.map_appLE _ _)).hom s).symm)


end Lib.HilbertModularForms.Geometry.Engine
