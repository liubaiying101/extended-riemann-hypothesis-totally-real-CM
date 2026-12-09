module

public import Lib.HilbertGalois.Carayol.CarayolTangentGoodArith
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.TotallySplit
import TauCeti.FieldTheory.Galois.Complex

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma carayolFcm_coe (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane) (a : 𝓞 (cmCompositum F d)) :
    carayolFcm (τ₀ := τ₀) (d := d) z a = carayolFcmE τ₀ d (a : cmCompositum F d) := by
  refine LinearMap.ext fun u ↦ ?_
  ext τ' i j
  exact carayolCMActionFun_apply_eq τ₀ d z a u τ' i j

omit [NumberField.IsTotallyReal F] in
lemma carayolFcmE_smul_ne_zero (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {c : cmCompositum F d} (hc : c ≠ 0)
    {u : carayolTangentSpace F} (hcu : carayolFcmE τ₀ d c u = 0) : u = 0 := by
  ext τ' i j
  have h1 : (carayolFcmE τ₀ d c u) τ' i j = 0 := congrFun (congrFun (congrFun hcu τ') i) j
  dsimp only [carayolFcmE, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk] at h1
  rcases mul_eq_zero.mp h1 with hc0 | hu0
  · exfalso; apply hc
    open scoped Classical in split_ifs at hc0 with hτ hj
    · exact (cmEmbAt F d τ₀).injective (by simpa using hc0)
    · exact (cmEmbAt F d τ₀).injective (by simpa using star_eq_zero.mp hc0)
    · exact (cmEmbAt F d τ').injective (by simpa using star_eq_zero.mp hc0)
  · exact hu0

def carayolRwToE (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (wE : New.FinPlace (cmCompositum F d)) :
    Localization.AtPrime wE.asIdeal →+* cmCompositum F d :=
  IsLocalization.lift (M := wE.asIdeal.primeCompl) (g := algebraMap (𝓞 (cmCompositum F d)) _)
    fun y ↦ IsUnit.mk0 (y.1 : cmCompositum F d) <| by
      intro h0
      have hy0 : y.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.mp h0
      exact y.2 (hy0.symm ▸ wE.asIdeal.zero_mem)

omit [NumberField.IsTotallyReal F] in
lemma carayolRwToE_algebraMap (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (wE : New.FinPlace (cmCompositum F d)) (a : 𝓞 (cmCompositum F d)) :
    carayolRwToE (F := F) d wE (algebraMap (𝓞 (cmCompositum F d)) _ a) = a :=
  IsLocalization.lift_eq _ a

omit [NumberField.IsTotallyReal F] in
lemma carayolRwToE_injective (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (wE : New.FinPlace (cmCompositum F d)) :
    Function.Injective (carayolRwToE (F := F) d wE) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective wE.asIdeal.primeCompl x
  have ha0 : carayolRwToE (F := F) d wE (IsLocalization.mk' _ a s) = 0 := hx
  dsimp only [carayolRwToE] at ha0
  rw [IsLocalization.lift_mk'_spec] at ha0
  have hzero : algebraMap (𝓞 (cmCompositum F d)) (cmCompositum F d) a = 0 := by
    rw [mul_zero] at ha0
    exact ha0
  have ha_zero : a = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.mp hzero
  simp [ha_zero]

lemma carayol_finrank_MO_eq_four (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane)
    (L : Submodule ℤ (carayolTangentSpace F)) [New.IsFullRankLattice L]
    (hL_cm : ∀ c : 𝓞 (cmCompositum F d), ∀ u ∈ L,
      carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u ∈ L)
    (wE : New.FinPlace (cmCompositum F d)) :
    let R_w := Localization.AtPrime wE.asIdeal
    letI : Module R_w (carayolTangentSpace F) :=
      Module.compHom (carayolTangentSpace F) ((carayolFcmE τ₀ d).comp (carayolRwToE (F := F) d wE))
    let L_O := carayolLOSub τ₀ d z L hL_cm
    let M_O : Submodule R_w (carayolTangentSpace F) :=
      Submodule.span R_w (L_O : Set (carayolTangentSpace F))
    Module.Finite R_w M_O ∧ Module.Free R_w M_O ∧ Module.finrank R_w M_O = 4 := by
  let E := cmCompositum F d
  let Fcm := carayolFcm (τ₀ := τ₀) (d := d) z
  let Fcm_E := carayolFcmE τ₀ d
  let _ : Module (𝓞 E) (carayolTangentSpace F) := Module.compHom (carayolTangentSpace F) Fcm
  let _ : Module E (carayolTangentSpace F) := Module.compHom (carayolTangentSpace F) Fcm_E
  have hFcm_coe (a : 𝓞 E) : Fcm a = Fcm_E (a : E) := carayolFcm_coe τ₀ d z a
  have h_smul_E_ne_zero {c : E} (hc : c ≠ 0) {u : carayolTangentSpace F} (hcu : c • u = 0) :
      u = 0 := carayolFcmE_smul_ne_zero τ₀ d hc hcu
  have h_tower_OE : IsScalarTower (𝓞 E) E (carayolTangentSpace F) :=
    ⟨fun a c u ↦ by
      change Fcm_E ((a : E) * c) u = Fcm a (Fcm_E c u)
      rw [hFcm_coe, map_mul]; rfl⟩
  have h_smul_Q (q : ℚ) (u : carayolTangentSpace F) :
      (algebraMap ℚ E q) • u = q • u := by
    ext τ' i j
    have hq_lhs : ((algebraMap ℚ E q) • u) τ' i j = (Fcm_E (algebraMap ℚ E q) u) τ' i j := rfl
    have hq_rhs : (q • u) τ' i j = (q : ℂ) * u τ' i j := Rat.smul_def q (u τ' i j)
    rw [hq_lhs, hq_rhs]
    dsimp only [Fcm_E, carayolFcmE, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    open scoped Classical in split_ifs <;> simp [map_ratCast]
  let L_O := carayolLOSub τ₀ d z L hL_cm
  let R_w := Localization.AtPrime wE.asIdeal
  have _ : IsDiscreteValuationRing R_w :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 E) wE.ne_bot R_w
  let toE : R_w →+* E := carayolRwToE (F := F) d wE
  have h_toE_inj : Function.Injective toE := carayolRwToE_injective (F := F) d wE
  let _ : Module R_w (carayolTangentSpace F) :=
    Module.compHom (carayolTangentSpace F) (Fcm_E.comp toE)
  have h_smul_Rw (r : R_w) (u : carayolTangentSpace F) : r • u = (toE r) • u := rfl
  let M_O : Submodule R_w (carayolTangentSpace F) :=
    Submodule.span R_w (L_O : Set (carayolTangentSpace F))
  let bL : Module.Basis (Fin (Module.finrank ℤ L)) ℤ L := Module.finBasis ℤ L
  let bR : Module.Basis (Fin (Module.finrank ℤ L)) ℝ (carayolTangentSpace F) :=
    bL.ofZLatticeBasis ℝ L
  have h_M_O_fg : Module.Finite R_w M_O := by
    have h_span : M_O = Submodule.span R_w (Set.range fun i ↦ (bL i : carayolTangentSpace F)) := by
      apply le_antisymm
      · rw [Submodule.span_le]; intro u hu
        have huL : u ∈ L := hu
        have hrep : ∑ i, bL.repr ⟨u, huL⟩ i • (bL i : carayolTangentSpace F) = u := by
          have h := congrArg Subtype.val (bL.sum_repr ⟨u, huL⟩)
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h
        rw [← hrep]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul R_w]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ (bL i).2)
    rw [h_span]
    exact Module.Finite.span_of_finite R_w (Set.finite_range _)
  have _ : Module.Flat R_w M_O :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (eq_bot_iff.mpr fun ⟨x, hx⟩ ⟨a, ha⟩ ↦ by
      have ha0 : toE a.1 • x = 0 := congrArg Subtype.val ha
      have ha_ne : toE a.1 ≠ 0 :=
        (map_ne_zero_iff toE h_toE_inj).mpr (nonZeroDivisors.ne_zero a.2)
      exact Subtype.ext (h_smul_E_ne_zero ha_ne ha0))
  have h_M_O_free : Module.Free R_w M_O := Module.free_of_flat_of_isLocalRing
  let modMO : Module R_w M_O := inferInstance
  let _ : SMul R_w M_O := modMO.toSMul
  let _ : HSMul R_w M_O M_O := @instHSMul R_w M_O modMO.toSMul
  let bM := Module.finBasis R_w M_O
  let m : ℕ := Module.finrank R_w M_O
  let W_E : Submodule E (carayolTangentSpace F) :=
    Submodule.span E (L_O : Set (carayolTangentSpace F))
  let modWE : Module E W_E := inferInstance
  let _ : SMul E W_E := modWE.toSMul
  let _ : HSMul E W_E W_E := @instHSMul E W_E modWE.toSMul
  have h_li_WE_fn : LinearIndependent E (fun i : Fin m ↦ (bM i : carayolTangentSpace F)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    choose a s hs_nzd has using fun j ↦ IsFractionRing.div_surjective (A := 𝓞 E) (c j)
    let P : 𝓞 E := ∏ j : Fin m, s j
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hs_nzd j)
    let d_O (j : Fin m) : 𝓞 E := a j * ∏ k ∈ Finset.univ.erase j, s k
    have hd_eq (j : Fin m) : (P : E) * c j = (d_O j : E) := by
      rw [← has j, div_eq_mul_inv, show P = s j * ∏ k ∈ Finset.univ.erase j, s k from
        (Finset.mul_prod_erase Finset.univ (fun k ↦ s k) (Finset.mem_univ j)).symm]
      push_cast
      have hs0 : (s j : E) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero (hs_nzd j)
      field_simp [hs0]
      simp [d_O, mul_comm]
    have hsum : (∑ j : Fin m, (algebraMap (𝓞 E) R_w (d_O j)) • bM j : M_O) = (0 : M_O) :=
      Subtype.ext <| by
      rw [Submodule.coe_sum]
      have hc' : ∑ j : Fin m, c j • (bM j : carayolTangentSpace F) = 0 := hc
      have h1 : ∑ j : Fin m, (algebraMap (𝓞 E) R_w (d_O j)) • (bM j : carayolTangentSpace F) =
          (P : E) • ∑ j : Fin m, c j • (bM j : carayolTangentSpace F) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
        change (toE (algebraMap (𝓞 E) R_w (d_O j))) • (bM j : carayolTangentSpace F) =
          ((P : E) * c j) • (bM j : carayolTangentSpace F)
        rw [carayolRwToE_algebraMap]
        change ((d_O j : E)) • (bM j : carayolTangentSpace F) = _
        rw [← hd_eq j]
      rw [hc', smul_zero] at h1
      exact h1
    have hd_zero := Fintype.linearIndependent_iff.mp bM.linearIndependent _ hsum i
    have hd_E : (d_O i : E) = 0 := by
      have := congrArg toE hd_zero
      rwa [carayolRwToE_algebraMap, map_zero] at this
    exact (mul_eq_zero.mp ((hd_eq i).trans hd_E)).resolve_left (by exact_mod_cast hP_ne)
  have h_mem_WE : ∀ i : Fin m, (bM i : carayolTangentSpace F) ∈ W_E := fun i ↦ by
    have h_mem_MO : ∀ u ∈ M_O, u ∈ W_E := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact W_E.zero_mem
      | add x y _ _ hx hy => exact W_E.add_mem hx hy
      | smul r x _ hx => rw [h_smul_Rw]; exact W_E.smul_mem (toE r) hx
    exact h_mem_MO _ (bM i).2
  have h_li_WE : LinearIndependent E (fun i : Fin m ↦ (⟨bM i, h_mem_WE i⟩ : W_E)) :=
    LinearIndependent.of_comp W_E.subtype h_li_WE_fn
  let bW : Module.Basis (Fin m) E W_E := Module.Basis.mk h_li_WE (by
    intro ⟨x, hx⟩ _
    have h_span : W_E ≤ Submodule.span E (Set.range fun i : Fin m ↦ (bM i : carayolTangentSpace F)) := by
      rw [Submodule.span_le]; intro u hu
      have huM : u ∈ M_O := Submodule.subset_span hu
      have hrep : ∑ i : Fin m, bM.repr ⟨u, huM⟩ i • (bM i : carayolTangentSpace F) = u := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bM.sum_repr ⟨u, huM⟩)
      rw [← hrep]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [h_smul_Rw]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hx' := h_span hx
    have h_eq : (Submodule.span E (Set.range fun i : Fin m ↦ (⟨bM i, h_mem_WE i⟩ : W_E))).map W_E.subtype =
        Submodule.span E (Set.range fun i : Fin m ↦ (bM i : carayolTangentSpace F)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← h_eq] at hx'
    obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.mp hx'
    exact (congrArg (· ∈ _) (Subtype.ext hy_eq.symm)).mpr hy_mem)
  let W_Q : Submodule ℚ (carayolTangentSpace F) :=
    Submodule.span ℚ (L : Set (carayolTangentSpace F))
  have hWQ_eq_WE : ∀ u, u ∈ W_E ↔ u ∈ W_Q := by
    intro u
    constructor
    · intro hu
      induction hu using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact W_Q.zero_mem
      | add x y _ _ hx hy => exact W_Q.add_mem hx hy
      | smul r x _ ih =>
        obtain ⟨a, b, hb_nzd, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 E) r
        have hb_ne : (b : E) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb_nzd
        let P := minpoly ℚ (b : E)
        have hP_irred : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral (b : E))
        have hP_c0 : P.coeff 0 ≠ 0 := by
          intro h0
          have hX : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
          rcases hP_irred.dvd_iff.mp hX with hunit | hassoc
          · exact Polynomial.not_isUnit_X hunit
          · have hb0 : Polynomial.aeval (b : E) (Polynomial.X : Polynomial ℚ) = 0 :=
              Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hassoc.dvd (minpoly.aeval ℚ (b : E))
            simp [hb_ne] at hb0
        have hP_aeval : Polynomial.aeval (b : E) P = 0 := minpoly.aeval ℚ (b : E)
        have hP_decomp : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
          rw [add_comm]; exact (Polynomial.X_mul_divX_add P).symm
        have h_inv : (b : E)⁻¹ =
            -(P.coeff 0)⁻¹ • Polynomial.aeval (b : E) P.divX := by
          have h0 : algebraMap ℚ E (P.coeff 0) +
              (b : E) * Polynomial.aeval (b : E) P.divX = 0 := by
            rw [hP_decomp, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hP_aeval
            exact hP_aeval
          rw [Algebra.smul_def, map_neg, map_inv₀]
          apply mul_left_cancel₀ hb_ne
          rw [mul_inv_cancel₀ hb_ne]
          have hc0E : (algebraMap ℚ E (P.coeff 0)) ≠ 0 :=
            (map_ne_zero_iff (algebraMap ℚ E) (algebraMap ℚ E).injective).mpr hP_c0
          have h1 : (b : E) * (-(algebraMap ℚ E (P.coeff 0))⁻¹ *
              Polynomial.aeval (b : E) P.divX) =
              -(algebraMap ℚ E (P.coeff 0))⁻¹ *
                ((b : E) * Polynomial.aeval (b : E) P.divX) := by ring
          rw [h1, show (b : E) * Polynomial.aeval (b : E) P.divX =
              -algebraMap ℚ E (P.coeff 0) from eq_neg_of_add_eq_zero_right h0]
          field_simp [hc0E]
        have hr_eq : r = ∑ i ∈ Finset.range (P.divX.natDegree + 1),
            algebraMap ℚ E (-(P.coeff 0)⁻¹ * P.divX.coeff i) * ((a * b ^ i : 𝓞 E) : E) := by
          rw [← hab, div_eq_mul_inv, h_inv, Polynomial.aeval_eq_sum_range]
          rw [Algebra.smul_def, map_neg, map_inv₀, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, map_mul, map_neg, map_inv₀]
          push_cast; ring
        rw [hr_eq, Finset.sum_smul]
        refine W_Q.sum_mem fun i _ ↦ ?_
        rw [mul_smul, h_smul_Q]
        refine W_Q.smul_mem _ ?_
        have hx_smul : ∀ z ∈ W_Q, ∀ c : 𝓞 E, c • z ∈ W_Q := by
          intro z hz c
          induction hz using Submodule.span_induction with
          | mem w hw => exact Submodule.subset_span (L_O.smul_mem c hw)
          | zero => rw [smul_zero]; exact W_Q.zero_mem
          | add w₁ w₂ _ _ hw₁ hw₂ => rw [smul_add]; exact W_Q.add_mem hw₁ hw₂
          | smul q w _ hw =>
            have h_smul_comm : c • (q • w) = q • (c • w) := by
              have hcE : (c : E) • w = c • w := by
                rw [← mul_one (c : E), ← Algebra.smul_def, h_tower_OE.smul_assoc, one_smul]
              rw [← h_smul_Q q w, ← h_smul_Q q (c • w), ← h_tower_OE.smul_assoc,
                Algebra.smul_def, mul_comm, mul_smul, hcE]
            rw [h_smul_comm]
            exact W_Q.smul_mem q hw
        have hco : ((a * b ^ i : 𝓞 E) : E) • x = (a * b ^ i) • x := by
          rw [← mul_one ((a * b ^ i : 𝓞 E) : E), ← Algebra.smul_def, h_tower_OE.smul_assoc, one_smul]
        rw [hco]
        exact hx_smul x ih (a * b ^ i)
    · intro hu
      induction hu using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact W_E.zero_mem
      | add x y _ _ hx hy => exact W_E.add_mem hx hy
      | smul q x _ hx => rw [← h_smul_Q]; exact W_E.smul_mem _ hx
  have hfinrank_L : Module.finrank ℤ L = 8 * Module.finrank ℚ F := by
    have hR_eq : Module.finrank ℝ (carayolTangentSpace F) = Module.finrank ℤ L :=
      ((Module.finrank_eq_card_basis bR).trans (Fintype.card_fin _))
    have hRC : Module.finrank ℝ (carayolTangentSpace F) =
        2 * Module.finrank ℂ (carayolTangentSpace F) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (carayolTangentSpace F), Complex.finrank_real_complex]
    rw [← hR_eq, hRC, carayol_finrank_tangentSpace, carayolAbelianDim]; ring
  have hfinrank_WQ : Module.finrank ℚ W_Q = 8 * Module.finrank ℚ F := by
    have h_li : LinearIndependent ℚ (fun i : Fin (Module.finrank ℤ L) ↦ (bL i : carayolTangentSpace F)) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      have hcR : ∑ j, (c j : ℝ) • bR j = 0 := by
        simpa [bR, Module.Basis.ofZLatticeBasis_apply, ← Rat.cast_smul_eq_qsmul ℝ] using hc
      have h0 := Fintype.linearIndependent_iff.mp bR.linearIndependent _ hcR i
      exact (by simpa using h0)
    have h_mem : ∀ i, (bL i : carayolTangentSpace F) ∈ W_Q := fun i ↦ Submodule.subset_span (bL i).2
    let bWQ : Module.Basis (Fin (Module.finrank ℤ L)) ℚ W_Q := Module.Basis.mk
      (show LinearIndependent ℚ (fun i : Fin (Module.finrank ℤ L) ↦ (⟨bL i, h_mem i⟩ : W_Q)) from
        LinearIndependent.of_comp W_Q.subtype h_li)
      (by
        intro ⟨x, hx⟩ _
        have hsub : W_Q ≤ Submodule.span ℚ (Set.range fun i : Fin (Module.finrank ℤ L) ↦
            (bL i : carayolTangentSpace F)) := by
          rw [Submodule.span_le]; intro y hy
          have hrep : ∑ i, (bL.repr ⟨y, hy⟩ i : ℚ) • (bL i : carayolTangentSpace F) = y := by
            have h := congrArg Subtype.val (bL.sum_repr ⟨y, hy⟩)
            rw [Submodule.coe_sum] at h
            simp_rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℚ] at h; exact h
          rw [← hrep]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h_eq : (Submodule.span ℚ (Set.range fun i : Fin (Module.finrank ℤ L) ↦
            (⟨bL i, h_mem i⟩ : W_Q))).map W_Q.subtype =
            Submodule.span ℚ (Set.range fun i : Fin (Module.finrank ℤ L) ↦
              (bL i : carayolTangentSpace F)) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
        obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.mp (h_eq ▸ hsub hx)
        exact (congrArg (· ∈ _) (Subtype.ext hy_eq.symm)).mpr hy_mem)
    rw [Module.finrank_eq_card_basis bWQ, Fintype.card_fin, hfinrank_L]
  have hm_eq_4 : m = 4 := by
    let eQ : W_E ≃ₗ[ℚ] W_Q :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (hWQ_eq_WE x).mp hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (hWQ_eq_WE x).mpr hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
        map_smul' := fun _ ⟨_, _⟩ ↦ rfl }
    have h_eq : Module.finrank ℚ W_E = Module.finrank ℚ W_Q := eQ.finrank_eq
    let eQ_m : (Fin m → E) ≃ₗ[ℚ] W_E :=
      { toFun := fun f ↦ ⟨∑ i, f i • (bM i : carayolTangentSpace F),
          W_E.sum_mem fun i _ ↦ W_E.smul_mem (f i) (h_mem_WE i)⟩
        invFun := bW.equivFun
        left_inv := fun f ↦ by
          have h1 : (⟨∑ i, f i • (bM i : carayolTangentSpace F),
              W_E.sum_mem fun i _ ↦ W_E.smul_mem (f i) (h_mem_WE i)⟩ : W_E) =
              bW.equivFun.symm f := Subtype.ext <| by
            change ∑ i, f i • (bM i : carayolTangentSpace F) = W_E.subtype (bW.equivFun.symm f)
            rw [Module.Basis.equivFun_symm_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]; congr 1
            exact (congrArg Subtype.val (Module.Basis.mk_apply h_li_WE _ i)).symm
          dsimp only; rw [h1, bW.equivFun.apply_symm_apply]
        right_inv := fun u ↦ Subtype.ext <| by
          change ∑ i, bW.equivFun u i • (bM i : carayolTangentSpace F) = u.1
          have h := congrArg Subtype.val (bW.sum_repr u)
          rw [Submodule.coe_sum] at h
          exact (Finset.sum_congr rfl fun i _ ↦ by
            change bW.repr u i • (bM i : carayolTangentSpace F) =
              ((bW.repr u i • bW i : W_E) : carayolTangentSpace F)
            rw [SetLike.val_smul, Module.Basis.mk_apply]).trans h
        map_add' := fun f g ↦ Subtype.ext <| by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
        map_smul' := fun q f ↦ Subtype.ext <| by
          change (∑ i, (q • f i) • (bM i : carayolTangentSpace F)) =
            q • (∑ i, f i • (bM i : carayolTangentSpace F))
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, mul_smul, h_smul_Q] }
    have h_we_fin : Module.finrank ℚ W_E = m * Module.finrank ℚ E := by
      rw [← eQ_m.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [h_we_fin, cmCompositum_finrank_rat F d, hfinrank_WQ] at h_eq
    have hF_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
    nlinarith
  exact ⟨h_M_O_fg, h_M_O_free, hm_eq_4⟩

end Lib.HilbertGalois.Carayol
