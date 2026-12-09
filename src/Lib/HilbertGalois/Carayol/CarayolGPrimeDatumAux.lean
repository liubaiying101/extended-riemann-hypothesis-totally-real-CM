module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitInv
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolGPrimeSupport
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux
import Mathlib.Algebra.Order.Star.Int

/-!
# Auxiliary Lemmas for `G'` Elliptic Orbit Datum

1. `carayolAlgHeckeChar_principalIdele_weight` and `carayolAlgHeckeChar_centralSign`.
2. `exists_nat_mul_mem_ringOfIntegers` and uniform clearing parameters `exists_gPrime_uniform_datum_params`.
3. `gPrime_orbit_char_cancel`, `gPrime_orbit_det_prod`, and `gPrime_orbit_tau0_eq` matching
   `gPrimeEllipticOrbitTerm` against `ellipticSumTopE` / `ellipticSumZeroE`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Quaternion NumberField Matrix UpperHalfPlane ComplexConjugate

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CharAndDenom

lemma carayolAlgHeckeChar_principalIdele_weight {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (e : (cmCompositum F d)ˣ) :
    (χ_base.val.1 (New.principalIdele e) : ℂ) =
      ∏ τ : InfinitePlace F,
        cmEmbAt F d τ e.val ^ ((w.k τ : ℤ) + w.detPow τ - 2) *
          (starRingEnd ℂ (cmEmbAt F d τ e.val)) ^ (w.detPow τ) := by
  rw [χ_base.property.2 e, cmCompositum_emb_prod_split, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [hn₁ τ, hn₂ τ]
  congr 1
  · congr 1; ring
  · change ((starRingEnd ℂ) (cmEmbAt F d τ e.val)) ^ (-(-w.detPow τ)) = _
    rw [neg_neg]

lemma carayolAlgHeckeChar_centralSign {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {k : ℕ}
    (hw_par : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (isDual : Bool) (u : Fˣ) :
    ((if isDual then χ_base.val.1⁻¹ else χ_base.val.1)
        (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
      centralSign (if isDual then 4 - (k : ℤ) else (k : ℤ)) u := by
  let E := cmCompositum F d
  let u_E : Eˣ := Units.map (algebraMap F E).toMonoidHom u
  have hbase : (χ_base.val.1 (New.principalIdele u_E) : ℂ) = centralSign (k : ℤ) u := by
    rw [carayolAlgHeckeChar_principalIdele_weight χ_base hn₁ hn₂ u_E]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have h1 : cmEmbAt F d τ u_E.val = (realEmb τ u.val : ℂ) := (cmEmbAt_spec d τ).1 u.val
    have hne : (realEmb τ u.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr u.ne_zero)
    rw [h1, Complex.conj_ofReal, ← zpow_add₀ hne]
    congr 1; linarith [hw_par τ]
  cases isDual
  · simpa [u_E] using hbase
  · simp only [↓reduceIte, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rw [show Units.map (algebraMap F E).toMonoidHom u = u_E from rfl, hbase, centralSign,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← zpow_neg]; congr 1; ring

lemma exists_nat_mul_mem_ringOfIntegers {E : Type} [Field E] [NumberField E] (x : E) :
    ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ ((N : E) * x) := by
  obtain ⟨N, hN_ne, hN_mem⟩ := New.exists_natCast_smul_mem_of_isCompact E
    (M := New.𝔸f E) isCompact_singleton (New.isOpen_Ô.mem_nhds (New.Ô E).zero_mem)
  have hmem : algebraMap E (New.𝔸f E) ((N : E) * x) ∈ New.Ô E := by
    rw [map_mul, map_natCast]; simpa [smul_eq_mul] using hN_mem (algebraMap E (New.𝔸f E) x) rfl
  exact ⟨N, Nat.pos_of_ne_zero hN_ne, New.algebraMap_mem_Ô.mp hmem⟩

end CharAndDenom

section OrbitHelpers

omit [Algebra F New.Ω] in
lemma plusGroup_inv_det_pos {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) (d₀ : D.plusGroup τ₀) :
    0 < realEmb τ₀ (D.nrd (d₀.1⁻¹).val) := by
  rw [← (toGL2Real_trace_and_det D τ₀ hsplit d₀.1⁻¹).2]
  simp only [map_inv, Units.val_inv_eq_inv_val]
  exact inv_pos.mpr ((toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2 ▸ d₀.2)

/-- Elliptic `G'` conjugacy orbit index type `J` for `CarayolEllipticOrbitDatumE`. -/
abbrev gPrimeEllipticJ (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d)) : Type :=
  {j : Σ c : G'CurveComponents D d K', G'ConjOrbit D K' c.out //
    IsEllipticGPrimeConjOrbit τ₀ hsplit K' j.1.out j.2}

open Classical in
lemma finite_gPrimeEllipticJ_support (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    (hKo' : IsOpen (K' : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K') {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K', ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K' I a h (x * u) = gPrimeHeckeWeight D K' I a h x) :
    {j : gPrimeEllipticJ D τ₀ hsplit d K' |
      gPrimeHeckeWeight D K' I a h
        (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0}.Finite := by
  have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo'
  exact ((Set.finite_univ.sigma fun c _ ↦
      finite_gPrimeEllipticConjOrbit_support D τ₀ hF hindef hsplit 𝒪 hKo' hNeat I a h hRight c).preimage
    Subtype.val_injective.injOn).subset fun j hj ↦ ⟨trivial, j.2, hj⟩

lemma exists_gPrime_uniform_datum_params (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d)) (isDual : Bool)
    (S_J : Finset (gPrimeEllipticJ D τ₀ hsplit d K')) :
    let E := cmCompositum F d
    let J := gPrimeEllipticJ D τ₀ hsplit d K'
    ∃ (N_glob : ℕ) (N_j : J → ℕ), 0 < N_glob ∧ (∀ j, 0 < N_j j) ∧ (∀ j ∈ S_J, N_j j = N_glob) ∧
      (∀ j : J, let o_use := if isDual then gPrimeConjOrbitInv D K' j.1.1.out j.1.2 else j.1.2
        let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o_use.out.2
        let δ₀ : D.Carrierˣ := (⟨h90.choose, h90.choose_spec.choose_spec.1⟩ : D.plusGroup τ₀).1⁻¹
        let e_adj : Eˣ := h90.choose_spec.choose⁻¹
        (∀ x ∈ carayolRatLattice 𝒪 d 1,
          x * ((N_j j : E) • quatMap (algebraMap F E) δ₀.val) ∈ carayolRatLattice 𝒪 d 1) ∧
        IsIntegral ℤ ((N_j j : E) * e_adj.val)) := by
  classical
  let E := cmCompositum F d
  let J := gPrimeEllipticJ D τ₀ hsplit d K'
  let o_use (j : J) : G'ConjOrbit D K' j.1.1.out :=
    if isDual then gPrimeConjOrbitInv D K' j.1.1.out j.1.2 else j.1.2
  let δ₀ (j : J) : D.Carrierˣ :=
    let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) (o_use j).out.2
    (⟨h90.choose, h90.choose_spec.choose_spec.1⟩ : D.plusGroup τ₀).1⁻¹
  let e_adj (j : J) : Eˣ :=
    let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) (o_use j).out.2
    h90.choose_spec.choose⁻¹
  choose N_d hNd_pos hNd_stab using fun j : J ↦ exists_mul_carayolRatLattice_stable 𝒪 d 1 (δ₀ j)
  choose N_e hNe_pos hNe_mem using fun j : J ↦ exists_nat_mul_mem_ringOfIntegers (e_adj j).val
  let N_glob : ℕ := ∏ j ∈ S_J, (N_d j * N_e j)
  have hN_glob_pos : 0 < N_glob := Finset.prod_pos fun j _ ↦ Nat.mul_pos (hNd_pos j) (hNe_pos j)
  let N_j (j : J) : ℕ := if j ∈ S_J then N_glob else N_d j * N_e j
  refine ⟨N_glob, N_j, hN_glob_pos, fun j ↦ by
      dsimp only [N_j]; split_ifs; exact hN_glob_pos; exact Nat.mul_pos (hNd_pos j) (hNe_pos j),
    fun j hj ↦ by dsimp only [N_j]; simp [hj], fun j ↦ ⟨?_, ?_⟩⟩
  · have hdvd_d : N_d j ∣ N_j j := by
      dsimp only [N_j]; split_ifs with hj
      · exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hj)
      · exact dvd_mul_right _ _
    rcases hdvd_d with ⟨m, hm⟩
    intro x hx
    have hstab := hNd_stab j x hx
    have hmul_eq : x * ((N_j j : E) • quatMap (algebraMap F E) (δ₀ j).val) =
        m • (x * ((N_d j : E) • quatMap (algebraMap F E) (δ₀ j).val)) := by
      rw [hm, Nat.cast_mul, mul_comm (N_d j : E) (m : E), mul_smul, mul_smul_comm]
      exact Nat.cast_smul_eq_nsmul E m _
    rw [hmul_eq]
    exact (carayolRatLattice 𝒪 d 1).toAddSubgroup.nsmul_mem hstab m
  · have hdvd_e : N_e j ∣ N_j j := by
      dsimp only [N_j]; split_ifs with hj
      · exact dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hj)
      · exact dvd_mul_left _ _
    rcases hdvd_e with ⟨m, hm⟩
    have heq : (N_j j : E) * (e_adj j).val = ((m : ℤ) : E) * ((N_e j : E) * (e_adj j).val) := by
      rw [hm, Nat.cast_mul]; push_cast; ring
    rw [heq]
    exact (isIntegral_intCast (m : ℤ)).mul (hNe_mem j)

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma gPrime_orbit_det_prod (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {w : QuatWeight F} {N : ℕ} (hN : 0 < N) (δ₀ : D.Carrierˣ) :
    let uN : Fˣ := Units.mk0 (N : F) (Nat.cast_ne_zero.mpr hN.ne')
    (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 (centralUnit D uN * δ₀)).det.val ^ (-w.detPow τ.1)) =
      (N : ℂ) ^ (-2 * ∑ τ : {τ : InfinitePlace F // τ ≠ τ₀}, w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 δ₀).det.val ^ (-w.detPow τ.1) := by
  intro uN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdet_γ (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
      (D.toGL2Complex τ.1 (centralUnit D uN * δ₀)).det.val =
        (N : ℂ) ^ 2 * (D.toGL2Complex τ.1 δ₀).det.val := by
    rw [map_mul]
    have hc : (D.toGL2Complex τ.1 (centralUnit D uN)).val = (N : ℂ) • 1 := by
      let φ := quatComplexSplit (τ.1.embedding D.a) (τ.1.embedding D.b)
        ((map_ne_zero_iff _ τ.1.embedding.injective).mpr D.ha)
        ((map_ne_zero_iff _ τ.1.embedding.injective).mpr D.hb)
      change φ (quatMap τ.1.embedding (algebraMap F D.Carrier (N : F))) = _
      rw [show quatMap τ.1.embedding (algebraMap F D.Carrier (N : F)) =
          algebraMap ℂ _ (N : ℂ) by ext <;> simp [quatMap], φ.commutes]
      exact (mul_one _).symm.trans (Algebra.smul_def (N : ℂ) 1).symm
    change (D.toGL2Complex τ.1 (centralUnit D uN) * D.toGL2Complex τ.1 δ₀).val.det = _
    rw [Units.val_mul, hc, smul_mul_assoc, one_mul, Matrix.det_smul, Fintype.card_fin]; rfl
  have hfac (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
      (D.toGL2Complex τ.1 (centralUnit D uN * δ₀)).det.val ^ (-w.detPow τ.1) =
        (N : ℂ) ^ (-2 * w.detPow τ.1) * (D.toGL2Complex τ.1 δ₀).det.val ^ (-w.detPow τ.1) := by
    rw [hdet_γ τ, mul_zpow]
    congr 1; rw [← zpow_natCast (N : ℂ) 2, ← _root_.zpow_mul]; congr 1; ring
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  have hp (s : Finset {τ : InfinitePlace F // τ ≠ τ₀}) :
      (N : ℂ) ^ (-2 * ∑ τ ∈ s, w.detPow τ.1) = ∏ τ ∈ s, (N : ℂ) ^ (-2 * w.detPow τ.1) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, mul_add, zpow_add₀ hN0, ih]
  exact (hp Finset.univ).symm

private lemma local_char_pow_cancel {z z_bar : ℂ} (hz : z ≠ 0) (hzb : z_bar ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (dp : ℤ) (isDual : Bool) :
    (if isDual then z ^ (n - 2) else (z⁻¹) ^ (n - 2)) =
      (if isDual then z ^ ((n : ℤ) + dp - 2) * z_bar ^ dp
       else (z ^ ((n : ℤ) + dp - 2) * z_bar ^ dp)⁻¹) *
        (z * z_bar) ^ (if isDual then -dp else dp) := by
  have hn' : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  cases isDual
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [inv_pow, ← zpow_natCast, hn', ← zpow_neg, mul_inv, mul_zpow,
      ← zpow_neg z ((n : ℤ) + dp - 2), ← zpow_neg z_bar dp, mul_assoc _ (z_bar ^ (-dp)),
      mul_left_comm (z_bar ^ (-dp)), ← zpow_add₀ hzb, neg_add_cancel, zpow_zero, mul_one,
      ← zpow_add₀ hz]
    congr 1; ring
  · simp only [↓reduceIte]
    rw [← zpow_natCast, hn', mul_zpow, mul_assoc, mul_left_comm (z_bar ^ dp) (z ^ (-dp)),
      ← zpow_add₀ hzb, add_neg_cancel, zpow_zero, mul_one, ← zpow_add₀ hz]
    congr 1; ring

lemma gPrime_orbit_char_cancel (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw_ge : ∀ τ, 2 ≤ w.k τ)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hn₁ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hn₂ : ∀ τ : InfinitePlace F,
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (isDual : Bool) (d₀ : D.plusGroup τ₀) (e₀ : (cmCompositum F d)ˣ) {q_γ : ℚ}
    (hsimil_scale : algebraMap F (cmCompositum F d) (D.nrd d₀.1.val) * (e₀.val * star e₀.val) =
      ((q_γ : ℚ) : cmCompositum F d)) :
    let χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ := if isDual then χ_base.val.1⁻¹ else χ_base.val.1
    let δ₀ : D.Carrierˣ := if isDual then d₀.1 else d₀.1⁻¹
    let e_adj : (cmCompositum F d)ˣ := if isDual then e₀ else e₀⁻¹
    let M := D.toGL2Real τ₀ hsplit d₀.1
    (∏ τ : InfinitePlace F, cmEmbAt F d τ e_adj.val ^ (w.k τ - 2)) *
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 δ₀).det.val ^ (-w.detPow τ.1)) =
      (χ (New.principalIdele e₀) : ℂ)⁻¹ *
        (Real.sqrt M.det.val : ℂ) ^ (if isDual then 2 * w.detPow τ₀ else -(2 * w.detPow τ₀)) *
        ((q_γ : ℚ) : ℂ) ^ (if isDual then -∑ τ : InfinitePlace F, w.detPow τ
          else ∑ τ : InfinitePlace F, w.detPow τ) := by
  intro χ δ₀ e_adj M
  have hM_pos : 0 < M.det.val := by rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2
  have hsq : (Real.sqrt M.det.val : ℂ) ^ 2 = (M.det.val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM_pos.le]
  have hM0_c : (M.det.val : ℂ) = τ₀.embedding (D.nrd d₀.1.val) := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2, HilbertModularForms.realEmb,
      InfinitePlace.embedding_of_isReal_apply]
  have hd0_pos : 0 < realEmb τ₀ (D.nrd d₀.1.val) := d₀.2
  have hnrd_ne : D.nrd d₀.1.val ≠ 0 := fun h0 ↦ hd0_pos.ne' (by rw [h0, map_zero])
  have hnorm_tau (τ : InfinitePlace F) :
      cmEmbAt F d τ e₀.val * starRingEnd ℂ (cmEmbAt F d τ e₀.val) =
        ((q_γ : ℚ) : ℂ) * (τ.embedding (D.nrd d₀.1.val))⁻¹ := by
    have hm := congrArg (cmEmbAt F d τ) hsimil_scale
    rw [map_ratCast, map_mul, map_mul, (cmEmbAt_spec d τ).1, HilbertModularForms.realEmb,
      InfinitePlace.embedding_of_isReal_apply, New.map_star_complex, Complex.star_def] at hm
    have hτ_ne : τ.embedding (D.nrd d₀.1.val) ≠ 0 := (map_ne_zero _).mpr hnrd_ne
    field_simp [hτ_ne]
    linear_combination hm
  have hdet_c (τ : InfinitePlace F) : (D.toGL2Complex τ d₀.1).det.val = τ.embedding (D.nrd d₀.1.val) := by
    refine (quatNrd_algEquiv_mat_gen _ _).symm.trans ?_
    simp [QuatAlg.nrd, quatNrd, quatMap]
  have hprod_ram : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 δ₀).det.val ^ (-w.detPow τ.1)) =
      ∏ τ ∈ Finset.univ.erase τ₀,
        (τ.embedding (D.nrd d₀.1.val)) ^ (if isDual then -w.detPow τ else w.detPow τ) := by
    symm
    rw [Finset.prod_subtype (Finset.univ.erase τ₀) (p := (· ≠ τ₀)) fun _ ↦ by simp]
    refine Fintype.prod_congr _ _ fun τ ↦ ?_
    cases isDual
    · have hinv_d : (D.toGL2Complex τ.1 d₀.1⁻¹).det.val =
          ((D.toGL2Complex τ.1 d₀.1).det.val)⁻¹ := by rw [map_inv, map_inv, Units.val_inv_eq_inv_val]
      simp only [δ₀, Bool.false_eq_true, ↓reduceIte, hinv_d, inv_zpow, zpow_neg, inv_inv, hdet_c]
    · simp only [δ₀, ↓reduceIte, hdet_c]
  rw [hprod_ram, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀), mul_assoc,
    ← Finset.prod_mul_distrib]
  have hχ_split : (χ (New.principalIdele e₀) : ℂ)⁻¹ =
      (if isDual then
        cmEmbAt F d τ₀ e₀.val ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 2) *
          starRingEnd ℂ (cmEmbAt F d τ₀ e₀.val) ^ w.detPow τ₀
       else (cmEmbAt F d τ₀ e₀.val ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 2) *
          starRingEnd ℂ (cmEmbAt F d τ₀ e₀.val) ^ w.detPow τ₀)⁻¹) *
      ∏ τ ∈ Finset.univ.erase τ₀,
        if isDual then
          cmEmbAt F d τ e₀.val ^ ((w.k τ : ℤ) + w.detPow τ - 2) *
            starRingEnd ℂ (cmEmbAt F d τ e₀.val) ^ w.detPow τ
        else (cmEmbAt F d τ e₀.val ^ ((w.k τ : ℤ) + w.detPow τ - 2) *
          starRingEnd ℂ (cmEmbAt F d τ e₀.val) ^ w.detPow τ)⁻¹ := by
    cases isDual
    · simp only [χ, Bool.false_eq_true, ↓reduceIte,
        carayolAlgHeckeChar_principalIdele_weight χ_base hn₁ hn₂ e₀]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀), mul_inv,
        Finset.prod_inv_distrib]
    · simp only [χ, ↓reduceIte, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv,
        carayolAlgHeckeChar_principalIdele_weight χ_base hn₁ hn₂ e₀,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  have hτ₀_term : cmEmbAt F d τ₀ e_adj.val ^ (w.k τ₀ - 2) =
      (if isDual then
        cmEmbAt F d τ₀ e₀.val ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 2) *
          starRingEnd ℂ (cmEmbAt F d τ₀ e₀.val) ^ w.detPow τ₀
       else (cmEmbAt F d τ₀ e₀.val ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 2) *
          starRingEnd ℂ (cmEmbAt F d τ₀ e₀.val) ^ w.detPow τ₀)⁻¹) *
      (((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ₀ else w.detPow τ₀) *
        (Real.sqrt M.det.val : ℂ) ^ (if isDual then 2 * w.detPow τ₀ else -(2 * w.detPow τ₀))) := by
    have he_ne : cmEmbAt F d τ₀ e₀.val ≠ 0 := (map_ne_zero _).mpr e₀.ne_zero
    have hlc := local_char_pow_cancel he_ne (star_ne_zero.mpr he_ne) (hw_ge τ₀) (w.detPow τ₀) isDual
    simp_rw [Complex.star_def] at hlc
    have hlhs : cmEmbAt F d τ₀ e_adj.val ^ (w.k τ₀ - 2) =
        if isDual then cmEmbAt F d τ₀ e₀.val ^ (w.k τ₀ - 2)
        else (cmEmbAt F d τ₀ e₀.val)⁻¹ ^ (w.k τ₀ - 2) := by
      cases isDual <;> simp [e_adj, Units.val_inv_eq_inv_val]
    have hsqrt_eq : (cmEmbAt F d τ₀ e₀.val * starRingEnd ℂ (cmEmbAt F d τ₀ e₀.val)) ^
          (if isDual then -w.detPow τ₀ else w.detPow τ₀) =
        ((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ₀ else w.detPow τ₀) *
          (Real.sqrt M.det.val : ℂ) ^ (if isDual then 2 * w.detPow τ₀ else -(2 * w.detPow τ₀)) := by
      rw [hnorm_tau τ₀, ← hM0_c, mul_zpow, inv_zpow, ← zpow_neg, ← hsq, ← zpow_natCast _ 2, ← _root_.zpow_mul]
      congr 1; cases isDual <;> simp only [↓reduceIte, Bool.false_eq_true] <;> congr 1 <;> ring
    rw [hlhs, hlc, hsqrt_eq]
  have hram_prod : (∏ τ ∈ Finset.univ.erase τ₀,
        cmEmbAt F d τ e_adj.val ^ (w.k τ - 2) *
          τ.embedding (D.nrd d₀.1.val) ^ (if isDual then -w.detPow τ else w.detPow τ)) =
      (∏ τ ∈ Finset.univ.erase τ₀,
        if isDual then
          cmEmbAt F d τ e₀.val ^ ((w.k τ : ℤ) + w.detPow τ - 2) *
            starRingEnd ℂ (cmEmbAt F d τ e₀.val) ^ w.detPow τ
        else (cmEmbAt F d τ e₀.val ^ ((w.k τ : ℤ) + w.detPow τ - 2) *
          starRingEnd ℂ (cmEmbAt F d τ e₀.val) ^ w.detPow τ)⁻¹) *
      ∏ τ ∈ Finset.univ.erase τ₀,
        ((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ else w.detPow τ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have he_ne : cmEmbAt F d τ e₀.val ≠ 0 := (map_ne_zero _).mpr e₀.ne_zero
    have hlc := local_char_pow_cancel he_ne (star_ne_zero.mpr he_ne) (hw_ge τ) (w.detPow τ) isDual
    simp_rw [Complex.star_def] at hlc
    have hlhs : cmEmbAt F d τ e_adj.val ^ (w.k τ - 2) =
        if isDual then cmEmbAt F d τ e₀.val ^ (w.k τ - 2)
        else (cmEmbAt F d τ e₀.val)⁻¹ ^ (w.k τ - 2) := by
      cases isDual <;> simp [e_adj, Units.val_inv_eq_inv_val]
    rw [hlhs, hlc, mul_assoc, hnorm_tau τ, mul_zpow, mul_assoc, inv_zpow, ← zpow_neg]
    cases isDual <;> simp only [↓reduceIte, Bool.false_eq_true, neg_neg] <;>
      [rw [← zpow_add₀ ((map_ne_zero _).mpr hnrd_ne), neg_add_cancel, zpow_zero, mul_one];
       rw [← zpow_add₀ ((map_ne_zero _).mpr hnrd_ne), add_neg_cancel, zpow_zero, mul_one]]
  have hq_ne : ((q_γ : ℚ) : ℂ) ≠ 0 := by
    have hq_q : q_γ ≠ 0 := by
      intro h0
      have hm := hsimil_scale
      rw [h0, Rat.cast_zero, mul_eq_zero, mul_eq_zero] at hm
      rcases hm with h1 | h2 | h3
      · exact hnrd_ne ((injective_iff_map_eq_zero _).mp (algebraMap F (cmCompositum F d)).injective _ h1)
      · exact e₀.ne_zero h2
      · exact star_ne_zero.mpr e₀.ne_zero h3
    exact Rat.cast_ne_zero.mpr hq_q
  have hq_prod : ((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ₀ else w.detPow τ₀) *
        ∏ τ ∈ Finset.univ.erase τ₀,
          ((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ else w.detPow τ) =
      ((q_γ : ℚ) : ℂ) ^ (if isDual then -∑ τ : InfinitePlace F, w.detPow τ
        else ∑ τ : InfinitePlace F, w.detPow τ) := by
    have hpow_prod (s : Finset (InfinitePlace F)) (f : InfinitePlace F → ℤ) :
        ∏ τ ∈ s, ((q_γ : ℚ) : ℂ) ^ f τ = ((q_γ : ℚ) : ℂ) ^ ∑ τ ∈ s, f τ := by
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hq_ne, ih]
    rw [hpow_prod, ← zpow_add₀ hq_ne]
    cases isDual
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.add_sum_erase _ _ (Finset.mem_univ τ₀)]
    · simp only [↓reduceIte]; congr 1
      rw [Finset.sum_neg_distrib, ← neg_add, Finset.add_sum_erase _ _ (Finset.mem_univ τ₀)]
  calc _ = (χ (New.principalIdele e₀) : ℂ)⁻¹ *
        (Real.sqrt M.det.val : ℂ) ^ (if isDual then 2 * w.detPow τ₀ else -(2 * w.detPow τ₀)) *
        (((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ₀ else w.detPow τ₀) *
          ∏ τ ∈ Finset.univ.erase τ₀,
            ((q_γ : ℚ) : ℂ) ^ (if isDual then -w.detPow τ else w.detPow τ)) := by
          rw [hτ₀_term, hram_prod, hχ_split]; ring
    _ = _ := by rw [hq_prod]

end OrbitHelpers

end Lib.HilbertGalois.Carayol
