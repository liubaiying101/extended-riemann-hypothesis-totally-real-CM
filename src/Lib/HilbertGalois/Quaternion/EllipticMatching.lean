module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Lib.HilbertGalois.Quaternion.ArchimedeanMatching
import Lib.HilbertGalois.Quaternion.DefiniteCharProj
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.DefiniteTrace
import Lib.HilbertGalois.Quaternion.EllipticOrbitalUnfolding
import Lib.HilbertGalois.Quaternion.GL2PeterssonTrace
import Lib.HilbertGalois.Quaternion.HilbertReciprocity
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Term-by-term elliptic orbital matching and Shimizu–Bergman trace equality

Round-3 final glue skeleton (`Lib.HilbertGalois.Quaternion.EllipticMatching`):
* `elliptic_orbital_sum_eq_quat_orbital_sum`: term-by-term matching of `gl2EllOrbitalTerm` with
  `quatOrbitalTerm` for a definite quaternion algebra `D` split at all finite places (`k ≥ 3`,
  odd-`v₀(det)` test function `φ`).
* `trace_cuspFormsChar_eq_trace_definiteQuatFormsChar`: the Shimizu–Bergman holomorphic trace
  equality `Tr(φ | S_k(K₁(𝔫), ψ)) = Tr(φ_D | A_k(Dˣ, K₁(𝔫), ψ))`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma isOpen_K1Quat (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsOpen ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) :=
  (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).preimage e.isHomeomorph.continuous
omit [IsTotallyReal F] in
private lemma isCompact_K1Quat (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsCompact ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := by
  obtain ⟨_, g, hg₁, hg₂, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp e.isHomeomorph
  have hpre : ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) = g '' (K1 𝔫 : Set _) := by
    ext x; exact ⟨fun hx ↦ ⟨e.toMulEquiv x, hx, hg₁ x⟩, fun ⟨y, _, hx⟩ ↦ by rw [← hx]; change e.toMulEquiv (g y) ∈ K1 𝔫; rwa [hg₂ y]⟩
  rw [hpre]; exact (isCompact_level1 F 𝔫.1).image hg_cont
private lemma two_le_finrank_of_definite_split (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D) :
    2 ≤ Module.finrank ℚ F := by
  have hinf : D.ramInfPlaces = Set.univ := Set.eq_univ_iff_forall.mpr hdef
  have hfin : D.ramFinPlaces = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ hv ⟨e.localSplit v⟩
  have hcard : Set.ncard D.ramInfPlaces = Module.finrank ℚ F := by
    rw [hinf, Set.ncard_univ, Nat.card_eq_fintype_card, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← NumberField.IsTotallyReal.finrank]
  obtain ⟨m, hm⟩ := show Even (Module.finrank ℚ F) by simpa [hcard, hfin] using D.even_ramPlaces_card
  have := Module.finrank_pos (R := ℚ) (M := F); omega
omit [IsTotallyReal F] in
private lemma norm_unit_eq_one_or_neg_one (ε : (𝓞 F)ˣ) :
    Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 ∨ Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := by
  rw [show Algebra.norm ℚ ((ε : 𝓞 F) : F) = (Algebra.norm ℤ (ε : 𝓞 F) : ℚ) by simpa using (Algebra.coe_norm_int (ε : 𝓞 F)).symm]
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
omit [IsTotallyReal F] in
private lemma diagEmb_scalar_eq_scalarGL (ε : (𝓞 F)ˣ) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) =
      scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagEmb, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
omit [IsTotallyReal F] in
private lemma exists_ringOfIntegers_unit_of_scalar_mem_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰)
    {a : Fˣ} (ha : Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ gl2CenterUnitsIn 𝔫) :
    ∃ ε : (𝓞 F)ˣ, Units.map (algebraMap (𝓞 F) F).toMonoidHom ε = a ∧
      scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 := by
  have hK : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) ∈ K1 𝔫 := ha.2
  have hint := mem_range_integralGL_iff.mp (((level1_mono (K := F) (le_top : 𝔫.1 ≤ ⊤)).trans (level1_top F).le) hK)
  have ha1 : algebraMap F 𝔸ᶠ[𝓞 F, F] (a : F) ∈ integralAdeles (𝓞 F) F := by simpa [diagEmb, Matrix.GeneralLinearGroup.coe_scalar] using hint.1 0 0
  have ha2 : algebraMap F 𝔸ᶠ[𝓞 F, F] ((a⁻¹ : Fˣ) : F) ∈ integralAdeles (𝓞 F) F := by
    have h2 := hint.2 0 0
    have hinv : (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a))⁻¹ = diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹) := by rw [← map_inv, ← map_inv]
    have h00 : (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((a⁻¹ : Fˣ) : F) := by
      simp [-map_inv, -Units.val_inv_eq_inv_val, diagEmb, Matrix.GeneralLinearGroup.coe_scalar]
    rw [hinv] at h2; rwa [h00] at h2
  obtain ⟨ε₁, hε₁⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (a : F)).mp ha1
  obtain ⟨ε₂, hε₂⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) ((a⁻¹ : Fˣ) : F)).mp ha2
  let ε : (𝓞 F)ˣ := ⟨ε₁, ε₂, FaithfulSMul.algebraMap_injective (𝓞 F) F (by rw [map_mul, map_one, hε₁, hε₂, Units.mul_inv]),
    FaithfulSMul.algebraMap_injective (𝓞 F) F (by rw [map_mul, map_one, hε₁, hε₂, Units.inv_mul])⟩
  have hεF : Units.map (algebraMap (𝓞 F) F).toMonoidHom ε = a := Units.ext hε₁
  exact ⟨ε, hεF, by rwa [← hεF, diagEmb_scalar_eq_scalarGL] at hK⟩

private lemma symMatrix_scalar (n : ℕ) (c : ℂ) : symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ n • 1 := by
  have hlin : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = MvPolynomial.aeval fun j : Fin 2 ↦ MvPolynomial.C c * MvPolynomial.X j :=
    MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp [symLinHom]
  have hmon (j : Fin (n + 1)) : MvPolynomial.monomial (symExp n j) (1 : ℂ) = MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have hinj : Function.Injective (symExp n) := fun _ _ h ↦ Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
  ext i j
  have heval : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.monomial (symExp n j) 1) = MvPolynomial.monomial (symExp n j) (c ^ n) := by
    rw [hmon, hlin, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, mul_pow, mul_pow, mul_mul_mul_comm,
      ← MvPolynomial.C_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul, ← pow_add, show n - j.1 + j.1 = n by omega, ← hmon, MvPolynomial.C_mul_monomial, mul_one]
  simp [symMatrix, heval, MvPolynomial.coeff_monomial, hinj.eq_iff, Matrix.one_apply, eq_comm]

private lemma weightRep_centerUnitsHom (D : QuatAlg F) (k : ℕ) (a : Fˣ) :
    D.weightRep (QuatWeight.parallel k) (D.centerUnitsHom a) = (((Algebra.norm ℚ (a : F) : ℚ) : ℂ) ^ (k - 2)) • LinearMap.id := by
  have hnormC : ∏ τ : InfinitePlace F, τ.embedding (a : F) = ((Algebra.norm ℚ (a : F) : ℚ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (a : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (a : F)) (fun σ : F →ₐ[ℚ] ℂ ↦ σ (a : F)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ (fun w ↦ w.embedding (a : F)) (fun φ ↦ φ (a : F)) fun _ ↦ rfl
  have hgl (τ : InfinitePlace F) : (D.toGL2Complex τ (D.centerUnitsHom a)).val = τ.embedding (a : F) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [QuatAlg.toGL2Complex, quatComplexSplit, QuatAlg.centerUnitsHom, quatMap]
  refine LinearMap.ext fun v ↦ funext fun idx ↦ ?_; dsimp only [QuatWeight.parallel] at v idx
  change (∑ idx' : ∀ τ : InfinitePlace F, Fin (k - 2 + 1), (∏ τ : InfinitePlace F, ((D.toGL2Complex τ (D.centerUnitsHom a)).det.val) ^ (0 : ℤ)) *
    (∏ τ : InfinitePlace F, symMatrix (k - 2) (D.toGL2Complex τ (D.centerUnitsHom a)).val (idx τ) (idx' τ)) * v idx') = _
  have hterm (idx' : ∀ τ : InfinitePlace F, Fin (k - 2 + 1)) : (∏ τ : InfinitePlace F, ((D.toGL2Complex τ (D.centerUnitsHom a)).det.val) ^ (0 : ℤ)) *
      (∏ τ : InfinitePlace F, symMatrix (k - 2) (D.toGL2Complex τ (D.centerUnitsHom a)).val (idx τ) (idx' τ)) * v idx' =
      (∏ τ : InfinitePlace F, if idx' τ = idx τ then τ.embedding (a : F) ^ (k - 2) else 0) * v idx' := by
    simp only [zpow_zero, Finset.prod_const_one, one_mul]; congr 1
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [hgl, symMatrix_scalar]; simp [Matrix.one_apply, eq_comm]
  simp_rw [hterm]
  rw [Finset.sum_eq_single idx (fun idx' _ hne ↦ by obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hne; rw [Finset.prod_eq_zero (Finset.mem_univ τ) (ite_eq_right hτ), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ idx) h)]
  simp only [↓reduceIte, Finset.prod_pow, hnormC]; rfl

private lemma weightRep_centerUnitsIn_eq_one (D : QuatAlg F) (e : AdelicSplitIso D) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 → 0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {γ : D.Carrierˣ} (hγ : γ ∈ D.centerUnitsIn (D.K1Quat e 𝔫)) : D.weightRep (QuatWeight.parallel k) γ = 1 := by
  obtain ⟨⟨a, rfl⟩, hK⟩ := hγ
  obtain ⟨ε, rfl, hεK⟩ := exists_ringOfIntegers_unit_of_scalar_mem_gl2CenterUnitsIn 𝔫 ((adelicSplitIso_centerUnitsIn_iff D e 𝔫 a).mp ⟨⟨a, rfl⟩, hK⟩)
  have hpow : (((Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℚ) : ℂ) ^ (k - 2)) = 1 := by
    rcases hZ ε hεK with hpos | ⟨m, hm⟩
    · rcases norm_unit_eq_one_or_neg_one ε with h1 | hm1 <;> [simp [h1]; linarith]
    · have hev2 : Even (k - 2) := ⟨m - 1, by omega⟩; rcases norm_unit_eq_one_or_neg_one ε with h1 | hm1 <;> [simp [h1]; simp [hm1, hev2.neg_one_pow]]
  rw [weightRep_centerUnitsHom, show ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = ((ε : 𝓞 F) : F) from rfl, hpow, one_smul]; rfl
omit [NumberField F] [IsTotallyReal F] in
private lemma center_comm (D : QuatAlg F) {z : D.Carrierˣ} (hz : z ∈ D.centerUnits) (x : D.Carrierˣ) : x * z = z * x := by
  obtain ⟨a, rfl⟩ := hz; apply Units.ext; change x.val * algebraMap F D.Carrier a.val = algebraMap F D.Carrier a.val * x.val; exact (Algebra.commutes _ _).symm
omit [IsTotallyReal F] in
private lemma diagEmb_center_comm (D : QuatAlg F) {z : D.Carrierˣ} (hz : z ∈ D.centerUnits) (g : D.QuatAdelic) : g * D.diagEmb z = D.diagEmb z * g := by
  obtain ⟨a, rfl⟩ := hz; apply Units.ext; simp only [Units.val_mul]
  change (g : D.AdelicRing) * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) = (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * (g : D.AdelicRing)
  rw [show (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) by
    ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap], Algebra.commutes]
omit [IsTotallyReal F] in
private lemma quatEllStabCard_eq_of_conj_doubleCoset (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {δ₁ δ₂ g : D.Carrierˣ} {v : K} {x₁ x₂ : D.QuatAdelic} (hx : x₂ = D.diagEmb g * x₁ * v.1)
    (hcent : ∀ s, s ∈ quatProjCentralizer D K δ₁ ↔ g * s * g⁻¹ ∈ quatProjCentralizer D K δ₂) :
    quatEllStabCard D K δ₁ x₁ = quatEllStabCard D K δ₂ x₂ := by
  dsimp only [quatEllStabCard]
  let S₁ := quatProjCentralizer D K δ₁ ⊓ (K.map (MulAut.conj x₁).toMonoidHom).comap D.diagEmb
  let S₂ := quatProjCentralizer D K δ₂ ⊓ (K.map (MulAut.conj x₂).toMonoidHom).comap D.diagEmb
  have hS (s : D.Carrierˣ) : s ∈ S₁ ↔ g * s * g⁻¹ ∈ S₂ := ⟨fun ⟨hs, ⟨k, hk, hk_eq⟩⟩ ↦
    ⟨(hcent s).mp hs, ⟨v.1⁻¹ * k * v.1, K.mul_mem (K.mul_mem (K.inv_mem v.2) hk) v.2, by
      have hk' : x₁ * k * x₁⁻¹ = D.diagEmb s := hk_eq; change x₂ * (v.1⁻¹ * k * v.1) * x₂⁻¹ = D.diagEmb (g * s * g⁻¹); rw [hx, map_mul, map_mul, map_inv, ← hk']; group⟩⟩,
    fun ⟨hs, ⟨k, hk, hk_eq⟩⟩ ↦ ⟨(hcent s).mpr hs, ⟨v.1 * k * v.1⁻¹, K.mul_mem (K.mul_mem v.2 hk) (K.inv_mem v.2), by
      have hk' : x₂ * k * x₂⁻¹ = D.diagEmb (g * s * g⁻¹) := hk_eq; change x₁ * (v.1 * k * v.1⁻¹) * x₁⁻¹ = D.diagEmb s
      calc x₁ * (v.1 * k * v.1⁻¹) * x₁⁻¹ = (D.diagEmb g)⁻¹ * (x₂ * k * x₂⁻¹) * D.diagEmb g := by rw [hx]; group
        _ = D.diagEmb s := by rw [hk', map_mul, map_mul, map_inv]; group⟩⟩⟩
  let eS : S₁ ≃ S₂ := ⟨fun s ↦ ⟨g * s.1 * g⁻¹, (hS s.1).mp s.2⟩, fun s ↦ ⟨g⁻¹ * s.1 * g, (hS (g⁻¹ * s.1 * g)).mpr (by simp [mul_assoc])⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
  refine Nat.card_congr (Quotient.congr eS fun s₁ s₂ ↦ ?_); rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change (s₁ : D.Carrierˣ)⁻¹ * (s₂ : D.Carrierˣ) ∈ D.centerUnitsIn K ↔ (g * s₁.1 * g⁻¹)⁻¹ * (g * s₂.1 * g⁻¹) ∈ D.centerUnitsIn K
  rw [show (g * s₁.1 * g⁻¹)⁻¹ * (g * s₂.1 * g⁻¹) = g * (s₁.1⁻¹ * s₂.1) * g⁻¹ by group]
  exact ⟨fun h ↦ (D.instNormal_centerUnitsIn K).conj_mem _ h g, fun h ↦ by
    have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ h g⁻¹; rwa [show g⁻¹ * (g * (s₁.1⁻¹ * s₂.1) * g⁻¹) * g⁻¹⁻¹ = s₁.1⁻¹ * s₂.1 by group] at h1⟩
omit [IsTotallyReal F] in
private lemma quatOrbital_term_rel (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (δ : D.Carrierˣ) {x₁ x₂ : D.QuatAdelic}
    (hx : (quatEllDoubleCosetSetoid D (D.K1Quat e 𝔫) δ).r x₁ x₂) :
    ((quatEllStabCard D (D.K1Quat e 𝔫) δ x₁ : ℂ)⁻¹) * φ (e.toMulEquiv (x₁⁻¹ * D.diagEmb δ * x₁)) =
      ((quatEllStabCard D (D.K1Quat e 𝔫) δ x₂ : ℂ)⁻¹) * φ (e.toMulEquiv (x₂⁻¹ * D.diagEmb δ * x₂)) := by
  obtain ⟨t, u, rfl⟩ := hx; let K := D.K1Quat e 𝔫
  have hstab := quatEllStabCard_eq_of_conj_doubleCoset D K (δ₁ := δ) (δ₂ := δ) (v := u) (x₁ := x₁) (x₂ := D.diagEmb t.1 * x₁ * u.1) rfl fun s ↦
    ⟨fun hs ↦ (quatProjCentralizer D K δ).mul_mem ((quatProjCentralizer D K δ).mul_mem t.2 hs) ((quatProjCentralizer D K δ).inv_mem t.2),
     fun hs ↦ by simpa [mul_assoc] using (quatProjCentralizer D K δ).mul_mem ((quatProjCentralizer D K δ).mul_mem ((quatProjCentralizer D K δ).inv_mem t.2) hs) t.2⟩
  let z : D.Carrierˣ := t.1⁻¹ * δ * t.1 * δ⁻¹
  have hz : z ∈ D.centerUnitsIn K := (quatProjCentralizer D K δ).inv_mem t.2
  have htz : t.1⁻¹ * δ * t.1 = δ * z := (show t.1⁻¹ * δ * t.1 = z * δ by simp [z]).trans (center_comm D hz.1 δ).symm
  have hconj : (D.diagEmb t.1 * x₁ * u.1)⁻¹ * D.diagEmb δ * (D.diagEmb t.1 * x₁ * u.1) = u.1⁻¹ * ((x₁⁻¹ * D.diagEmb δ * x₁) * (D.diagEmb z * u.1)) := by
    calc (D.diagEmb t.1 * x₁ * u.1)⁻¹ * D.diagEmb δ * (D.diagEmb t.1 * x₁ * u.1)
        = u.1⁻¹ * x₁⁻¹ * D.diagEmb (t.1⁻¹ * δ * t.1) * x₁ * u.1 := by rw [map_mul, map_mul, map_inv]; group
      _ = u.1⁻¹ * (x₁⁻¹ * D.diagEmb δ * (D.diagEmb z * x₁) * u.1) := by rw [htz, map_mul]; group
      _ = u.1⁻¹ * ((x₁⁻¹ * D.diagEmb δ * x₁) * (D.diagEmb z * u.1)) := by rw [← diagEmb_center_comm D hz.1 x₁]; group
  rw [hstab]; congr 1
  conv_rhs => rw [hconj, map_mul, hφ.1 (e.toMulEquiv u.1⁻¹) (K.inv_mem u.2), map_mul, hφ.2.1 (e.toMulEquiv (D.diagEmb z * u.1)) (K.mul_mem hz.2 u.2)]

private noncomputable def quatConjTerm (D : QuatAlg F) (e : AdelicSplitIso D) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (δ : D.Carrierˣ) : ℂ :=
  (((finIdeleNorm (D.adelicNrd (D.diagEmb δ))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ) *
    ∑' q : Quotient (quatEllDoubleCosetSetoid D (D.K1Quat e 𝔫) δ), ((quatEllStabCard D (D.K1Quat e 𝔫) δ q.out : ℂ)⁻¹) * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out))

private lemma quatConjTerm_conj_eq (D : QuatAlg F) (e : AdelicSplitIso D) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 → 0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) {δ₁ δ₂ : D.Carrierˣ}
    (hconj : ConjClasses.mk (QuotientGroup.mk δ₂ : D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)) = ConjClasses.mk (QuotientGroup.mk δ₁)) :
    quatConjTerm D e k 𝔫 φ δ₂ = quatConjTerm D e k 𝔫 φ δ₁ := by
  let K := D.K1Quat e 𝔫; rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hconj
  obtain ⟨gq, hgq⟩ := hconj; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
  let z : D.Carrierˣ := δ₁⁻¹ * (g * δ₂ * g⁻¹)
  have hz : z ∈ D.centerUnitsIn K := QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq.symm)
  have hgd : g * δ₂ * g⁻¹ = δ₁ * z := by simp [z]
  have hznrd := finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K (isCompact_K1Quat D e 𝔫) hz.2
  have hz1 := weightRep_centerUnitsIn_eq_one D e hk 𝔫 hZ hz
  have hnrd : finIdeleNorm (D.adelicNrd (D.diagEmb δ₂)) = finIdeleNorm (D.adelicNrd (D.diagEmb δ₁)) := by
    have hconj_n : finIdeleNorm (D.adelicNrd (D.diagEmb (g * δ₂ * g⁻¹))) = finIdeleNorm (D.adelicNrd (D.diagEmb δ₂)) := by
      simp only [map_mul, map_inv, finIdeleNorm_mul]; rw [mul_comm (finIdeleNorm _), mul_assoc, ← finIdeleNorm_mul, mul_inv_cancel, finIdeleNorm_one, mul_one]
    have h1 := congrArg (fun x ↦ finIdeleNorm (D.adelicNrd (D.diagEmb x))) hgd; rwa [hconj_n, map_mul, map_mul, finIdeleNorm_mul, hznrd, mul_one] at h1
  have htr : LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ₂) = LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ₁) := by
    have h1 : (D.weightRep (QuatWeight.parallel k) g * D.weightRep (QuatWeight.parallel k) δ₂) * D.weightRep (QuatWeight.parallel k) g⁻¹ =
        D.weightRep (QuatWeight.parallel k) δ₁ := by simpa [map_mul, hz1] using congrArg (D.weightRep (QuatWeight.parallel k)) hgd
    rw [← h1, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hcent (t : D.Carrierˣ) : t ∈ quatProjCentralizer D K δ₂ ↔ g * t * g⁻¹ ∈ quatProjCentralizer D K δ₁ := by
    have heq : (g * t * g⁻¹) * δ₁ * (g * t * g⁻¹)⁻¹ * δ₁⁻¹ = g * (t * δ₂ * t⁻¹ * δ₂⁻¹) * g⁻¹ := by
      have hdz : δ₁ = (g * δ₂ * g⁻¹) * z⁻¹ := by rw [hgd]; group
      calc (g * t * g⁻¹) * δ₁ * (g * t * g⁻¹)⁻¹ * δ₁⁻¹ = (g * t * g⁻¹) * (g * δ₂ * g⁻¹) * (z⁻¹ * (g * t * g⁻¹)⁻¹) * z * (g * δ₂ * g⁻¹)⁻¹ := by rw [hdz]; group
        _ = g * (t * δ₂ * t⁻¹ * δ₂⁻¹) * g⁻¹ := by rw [← center_comm D (D.centerUnits.inv_mem hz.1) (g * t * g⁻¹)⁻¹]; group
    change _ ↔ (g * t * g⁻¹) * δ₁ * (g * t * g⁻¹)⁻¹ * δ₁⁻¹ ∈ D.centerUnitsIn K
    rw [heq]; exact ⟨fun h ↦ (D.instNormal_centerUnitsIn K).conj_mem _ h g, fun h ↦ by
      have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ h g⁻¹; rwa [show g⁻¹ * (g * (t * δ₂ * t⁻¹ * δ₂⁻¹) * g⁻¹) * g⁻¹⁻¹ = t * δ₂ * t⁻¹ * δ₂⁻¹ by group] at h1⟩
  let ψ : Quotient (quatEllDoubleCosetSetoid D K δ₂) ≃ Quotient (quatEllDoubleCosetSetoid D K δ₁) :=
    { toFun := Quotient.map (fun x ↦ D.diagEmb g * x) fun _ _ ⟨t, u, hxy⟩ ↦ ⟨⟨g * t.1 * g⁻¹, (hcent t.1).mp t.2⟩, u, by rw [hxy, map_mul, map_mul, map_inv]; group⟩
      invFun := Quotient.map (fun x ↦ D.diagEmb g⁻¹ * x) fun _ _ ⟨t, u, hxy⟩ ↦
        ⟨⟨g⁻¹ * t.1 * g, (hcent (g⁻¹ * t.1 * g)).mpr (by rw [show g * (g⁻¹ * t.1 * g) * g⁻¹ = t.1 by group]; exact t.2)⟩, u, by rw [hxy, map_mul, map_mul, map_inv]; group⟩
      left_inv q := by induction q using Quotient.inductionOn' with | h x => change Quotient.mk _ (D.diagEmb g⁻¹ * (D.diagEmb g * x)) = Quotient.mk _ x; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv q := by induction q using Quotient.inductionOn' with | h x => change Quotient.mk _ (D.diagEmb g * (D.diagEmb g⁻¹ * x)) = Quotient.mk _ x; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] }
  dsimp only [quatConjTerm]; rw [hnrd, htr]; congr 1
  refine (tsum_congr fun q ↦ ?_).trans (Equiv.tsum_eq ψ fun q ↦ ((quatEllStabCard D K δ₁ q.out : ℂ)⁻¹) * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ₁ * q.out)))
  have hstab := quatEllStabCard_eq_of_conj_doubleCoset D K (v := (1 : K)) (x₁ := q.out) (x₂ := D.diagEmb g * q.out) (by simp) hcent
  have heq : Quotient.mk (quatEllDoubleCosetSetoid D K δ₁) (D.diagEmb g * q.out) = ψ q := by (conv_rhs => rw [← Quotient.out_eq q]); rfl
  have hq : (quatEllDoubleCosetSetoid D K δ₁).r (D.diagEmb g * q.out) (ψ q).out := Quotient.exact (heq.trans (Quotient.out_eq (ψ q)).symm)
  have hφ_eq : φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ₂ * q.out)) = φ (e.toMulEquiv ((D.diagEmb g * q.out)⁻¹ * D.diagEmb δ₁ * (D.diagEmb g * q.out))) := by
    have hzc : g⁻¹ * z⁻¹ * g = z⁻¹ := by rw [center_comm D (D.centerUnits.inv_mem hz.1) g⁻¹]; group
    have h1 : D.diagEmb (g⁻¹ * δ₁ * g) = D.diagEmb δ₂ * D.diagEmb z⁻¹ := by rw [← hzc, ← map_mul, show δ₂ * (g⁻¹ * z⁻¹ * g) = g⁻¹ * (g * δ₂ * g⁻¹ * z⁻¹) * g by group, hgd]; congr 1; group
    have h2 : (D.diagEmb g * q.out)⁻¹ * D.diagEmb δ₁ * (D.diagEmb g * q.out) = (q.out⁻¹ * D.diagEmb δ₂ * q.out) * D.diagEmb z⁻¹ := by
      calc (D.diagEmb g * q.out)⁻¹ * D.diagEmb δ₁ * (D.diagEmb g * q.out) = q.out⁻¹ * D.diagEmb (g⁻¹ * δ₁ * g) * q.out := by rw [mul_inv_rev, map_mul, map_mul, map_inv]; group
        _ = q.out⁻¹ * D.diagEmb δ₂ * (D.diagEmb z⁻¹ * q.out) := by rw [h1]; group
        _ = (q.out⁻¹ * D.diagEmb δ₂ * q.out) * D.diagEmb z⁻¹ := by rw [← diagEmb_center_comm D (D.centerUnits.inv_mem hz.1) q.out]; group
    conv_rhs => rw [h2, map_mul, hφ.2.1 (e.toMulEquiv (D.diagEmb z⁻¹)) (K.inv_mem hz.2)]
  rw [hstab, hφ_eq, quatOrbital_term_rel D e 𝔫 hφ δ₁ hq]

/-- **Term-by-term elliptic orbital sum matching** between `GL₂/F` and definite `Dˣ/F` (split at
all finite places) for `k ≥ 3` and odd-`v₀(det)` test functions `φ`. -/
theorem elliptic_orbital_sum_eq_quat_orbital_sum
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ) :
    ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' =
      ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits),
        quatOrbitalTerm D k (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ) c := by
  let K := D.K1Quat e 𝔫
  rw [sum_quatOrbitalTerm_eq_projConjSum D hdef k K (isOpen_K1Quat D e 𝔫) (isCompact_K1Quat D e 𝔫)
    (fun _ hγ ↦ weightRep_centerUnitsIn_eq_one D e hk 𝔫 hZ hγ) (isQuatTestFn_pullback D e k 𝔫 hφ)]
  have hrhs_eq (c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) : LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) c''.out.out) *
      ∑' q : Quotient (quatEllDoubleCosetSetoid D K c''.out.out), ((quatEllStabCard D K c''.out.out q.out : ℂ)⁻¹) * pullbackQuatTestFn D e k φ (q.out⁻¹ * D.diagEmb c''.out.out * q.out) =
      quatConjTerm D e k 𝔫 φ c''.out.out := by
    have hq_pull (q : Quotient (quatEllDoubleCosetSetoid D K c''.out.out)) : ((quatEllStabCard D K c''.out.out q.out : ℂ)⁻¹) * pullbackQuatTestFn D e k φ (q.out⁻¹ * D.diagEmb c''.out.out * q.out) =
        (((finIdeleNorm (D.adelicNrd (D.diagEmb c''.out.out))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * (((quatEllStabCard D K c''.out.out q.out : ℂ)⁻¹) * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb c''.out.out * q.out))) := by
      simp only [pullbackQuatTestFn, finIdeleNorm_adelicNrd_conj]; ring
    simp_rw [hq_pull, tsum_mul_left, quatConjTerm]; ring
  simp_rw [hrhs_eq]
  have hcent_zero (c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (hc : c''.out.out ∈ D.centerUnits) : quatConjTerm D e k 𝔫 φ c''.out.out = 0 := by
    obtain ⟨a, ha⟩ := hc
    have hφ0 (q : Quotient (quatEllDoubleCosetSetoid D K c''.out.out)) : φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb c''.out.out * q.out)) = 0 := by
      by_contra hne; have hodd' := hodd _ hne
      have hdet : (e.toMulEquiv (q.out⁻¹ * D.diagEmb c''.out.out * q.out)).det = (Units.map (algebraMap F (New.𝔸f F)).toMonoidHom a) ^ 2 := by
        rw [e.map_nrd, map_mul, map_mul, map_inv, mul_comm (D.adelicNrd q.out)⁻¹ _, mul_assoc, inv_mul_cancel, mul_one]
        apply Units.ext; change quatNrd (quatMap (algebraMap F (New.𝔸f F)) c''.out.out.val) = _
        have hq : quatNrd (quatMap (algebraMap F (New.𝔸f F)) c''.out.out.val) = algebraMap F (New.𝔸f F) (D.nrd c''.out.out.val) := by simp [quatNrd, quatMap]
        rw [hq, ← ha]; simp [QuatAlg.centerUnitsHom, quatNrd, QuaternionAlgebra.coe_algebraMap, sq]
      rw [HasOddDetOrd, detOrdAt, hdet, adicOrd_pow] at hodd'; exact (Int.not_odd_iff_even.mpr (even_two_mul _)) (by simpa using hodd')
    simp_rw [quatConjTerm, hφ0, mul_zero, tsum_zero, mul_zero]
  obtain ⟨f, hf⟩ := elliptic_conjClasses_bijection D hdef e 𝔫
  have hmatch (c' : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out}) :
      gl2EllOrbitalTerm k 𝔫 φ c'.1 = quatConjTerm D e k 𝔫 φ (f c').1.out.out := by
    obtain ⟨δ, hδ_mk, hδ_tr, hδ_nrd⟩ := hf c'
    have hconj : ConjClasses.mk (QuotientGroup.mk ((f c').1.out.out) : D.Carrierˣ ⧸ D.centerUnitsIn K) = ConjClasses.mk (QuotientGroup.mk δ) := by
      rw [QuotientGroup.out_eq', (ConjClasses.quotient_mk_eq_mk (f c').1.out).symm.trans (Quotient.out_eq (f c').1), hδ_mk]
    rw [quatConjTerm_conj_eq D e hk 𝔫 hZ hφ hconj]; simp only [gl2EllOrbitalTerm, c'.2, ↓reduceIte, quatConjTerm]
    rw [← trace_weightRep_eq_prod_ellOrbital1D D hdef e hk δ c'.1.out.out c'.2 hδ_tr hδ_nrd, finite_adelic_orbital_eq_of_matching D hdef e 𝔫 hφ c'.2 hδ_tr hδ_nrd, mul_assoc]
  let S := (finite_support_gl2EllOrbitalTerm k 𝔫 hφ).toFinset
  let p : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) → Prop := fun c' ↦ IsTotallyImaginaryElliptic c'.out.out
  let S_sub : Finset {c' // p c'} := S.subtype p
  have hp_mem : ∀ c' ∈ S, p c' := fun c' hc' ↦ by by_contra hnot; exact (show gl2EllOrbitalTerm k 𝔫 φ c' ≠ 0 by simpa [S] using hc') (by simp [gl2EllOrbitalTerm]; exact fun h ↦ absurd h hnot)
  have hlhs : ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' = ∑ c' ∈ S_sub, gl2EllOrbitalTerm k 𝔫 φ c'.1 := by
    rw [tsum_eq_sum (s := S) fun c' hc' ↦ by by_contra hne; exact hc' (by simpa [S] using hne)]
    refine (Finset.sum_nbij (s := S_sub) (t := S) Subtype.val (fun _ h ↦ (Finset.mem_subtype (p := p)).mp h)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun c' hc' ↦ ⟨⟨c', hp_mem c' hc'⟩, (Finset.mem_subtype (p := p)).mpr hc', rfl⟩) (fun _ _ ↦ rfl)).symm
  let T_sub : Finset (ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) := S_sub.image (fun c' ↦ (f c').1)
  have hrhs : ∑' c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K), quatConjTerm D e k 𝔫 φ c''.out.out = ∑ c'' ∈ T_sub, quatConjTerm D e k 𝔫 φ c''.out.out := by
    refine tsum_eq_sum fun c'' hc'' ↦ ?_; by_cases hnc : c''.out.out ∈ D.centerUnits
    · exact hcent_zero c'' hnc
    · let c' := f.symm ⟨c'', hnc⟩; have hfc' : (f c').1 = c'' := congrArg Subtype.val (f.apply_symm_apply ⟨c'', hnc⟩)
      have h0 : gl2EllOrbitalTerm k 𝔫 φ c'.1 = 0 := by by_contra hne; exact hc'' (Finset.mem_image.mpr ⟨c', (Finset.mem_subtype (p := p)).mpr (by simpa [S] using hne), hfc'⟩)
      rw [← hfc', ← hmatch c', h0]
  rw [hlhs, hrhs, Finset.sum_image (fun a _ b _ hab ↦ f.injective (Subtype.ext hab))]
  exact Finset.sum_congr rfl fun c' _ ↦ hmatch c'

private lemma cuspFormsChar_subsingleton_of_not_hZ {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {ε : (𝓞 F)ˣ}
    (hεK : scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫) (hneg : Algebra.norm ℚ ((ε : 𝓞 F) : F) ≤ 0) (hk_odd : Odd k) :
    Subsingleton (CuspFormsChar (k : ℤ) 𝔫 ψ) := by
  have hnorm : Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := (norm_unit_eq_one_or_neg_one ε).resolve_left (fun h1 ↦ by linarith)
  let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε; let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) εF
  have hγ_det : (γ : Matrix (Fin 2) (Fin 2) F).det = ((ε : 𝓞 F) : F) ^ 2 := by simp [γ, εF, Matrix.GeneralLinearGroup.coe_scalar, sq]
  have hγ_plus : γ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]; intro τ _; change 0 < realEmb τ (γ : Matrix (Fin 2) (Fin 2) F).det
    rw [hγ_det, map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero))
  have hγ_K1 : diagEmb γ ∈ K1 𝔫 := by change diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) ∈ K1 𝔫; rwa [diagEmb_scalar_eq_scalarGL]
  have hsmul (z : HilbertHalfSpace F) : γ • z = z := by
    ext τ; have ha : realEmb τ ((ε : 𝓞 F) : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero)
    have hdet : 0 < ((toGLReal τ γ).det : ℝ) := by change 0 < ((realEmb τ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det; rw [← RingHom.map_det, hγ_det, map_pow]; exact sq_pos_of_ne_zero ha
    change ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) = (z τ : ℂ); rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    have hnum : UpperHalfPlane.num (toGLReal τ γ) (z τ) = (realEmb τ ((ε : 𝓞 F) : F) : ℂ) * (z τ : ℂ) := by simp [UpperHalfPlane.num, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
    have hden : UpperHalfPlane.denom (toGLReal τ γ) (z τ) = (realEmb τ ((ε : 𝓞 F) : F) : ℂ) := by simp [UpperHalfPlane.denom, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
    rw [hnum, hden, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha)]
  refine ⟨fun f₁ f₂ ↦ Subtype.ext <| funext fun z ↦ funext fun g ↦ ?_⟩
  have hzero (f : CuspFormsChar (k : ℤ) 𝔫 ψ) : f.1 z g = 0 := by
    have hf := CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 ψ f.2; have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ_plus g) z
    have hcomm : diagEmb γ * g = g * diagEmb γ := by apply Units.ext; ext i j; simp [γ, diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hinv (w : HilbertHalfSpace F) : f.1 w (diagEmb γ * g) = f.1 w g := by rw [hcomm]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hγ_K1 w g
    simp only [slash, hsmul, hinv] at haut
    have hdetN : detNormFactor (k : ℤ) γ = 1 := by have hdet' : (γ.det : F) = ((ε : 𝓞 F) : F) ^ 2 := hγ_det; simp only [detNormFactor, hdet', map_pow, hnorm]; norm_num
    have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) = -1 := by
      have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w γ) (z w) = (realEmb w ((ε : 𝓞 F) : F) : ℂ) := by simp [UpperHalfPlane.denom, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
      simp_rw [hden]; rw [Finset.prod_zpow, ← Complex.ofReal_prod, prod_realEmb_eq_norm, hnorm]
      have hneg1 : (((-1 : ℚ) : ℝ) : ℂ) ^ (k : ℤ) = -1 := by rw [Rat.cast_neg, Rat.cast_one, Complex.ofReal_neg, Complex.ofReal_one, zpow_natCast]; exact hk_odd.neg_one_pow
      rw [zpow_neg, hneg1, inv_neg, inv_one]
    rw [automorphyFactor, hdetN, hprod, one_mul, neg_one_mul] at haut
    exact (mul_eq_zero.mp (show (2 : ℂ) * f.1 z g = 0 by linear_combination -haut)).resolve_left two_ne_zero
  rw [hzero f₁, hzero f₂]

private lemma definiteQuatFormsChar_subsingleton_of_not_hZ (D : QuatAlg F) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {ε : (𝓞 F)ˣ}
    (hεK : scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫) (hneg : Algebra.norm ℚ ((ε : 𝓞 F) : F) ≤ 0) (hk_odd : Odd k) :
    Subsingleton (DefiniteQuatFormsChar D e k 𝔫 ψ) := by
  have hnorm : Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := (norm_unit_eq_one_or_neg_one ε).resolve_left (fun h1 ↦ by linarith)
  let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε; let γ : D.Carrierˣ := D.centerUnitsHom εF
  have hgl2 : Matrix.GeneralLinearGroup.scalar (Fin 2) εF ∈ gl2CenterUnitsIn 𝔫 := ⟨⟨εF, rfl⟩, by
    change diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) ∈ K1 𝔫; rwa [diagEmb_scalar_eq_scalarGL]⟩
  have hγK : γ ∈ D.centerUnitsIn (D.K1Quat e 𝔫) := (adelicSplitIso_centerUnitsIn_iff D e 𝔫 εF).mpr hgl2
  have hodd : Odd (k - 2) := by rcases hk_odd with ⟨m, rfl⟩; refine ⟨m - 1, by omega⟩
  have hrep : D.weightRep (QuatWeight.parallel k) γ = -1 := by
    rw [weightRep_centerUnitsHom]; change (((Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℚ) : ℂ) ^ (k - 2)) • LinearMap.id = -1; rw [hnorm]; norm_num [hodd.neg_one_pow]; rfl
  refine ⟨fun f₁ f₂ ↦ Subtype.ext <| funext fun g ↦ ?_⟩
  have hzero (f : DefiniteQuatFormsChar D e k 𝔫 ψ) : f.1 g = 0 := by
    have hf1 := f.2.1.2.1 γ g; have hf2 := f.2.1.2.2 (D.diagEmb γ) hγK.2 g; rw [← diagEmb_center_comm D hγK.1 g, hf2, hrep] at hf1
    exact (smul_eq_zero.mp (show (2 : ℂ) • f.1 g = 0 by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (by simpa using hf1))).resolve_left two_ne_zero
  rw [hzero f₁, hzero f₂]

/-- **Shimizu–Bergman Holomorphic Trace Equality** (even `[F : ℚ]`, `k ≥ 3`): for a totally
definite `D/F` split at all finite places and any `K₁(𝔫)`-bi-invariant test function `φ` supported
on `HasOddDetOrd v₀`, the traces of `φ` on `S_k(K₁(𝔫), ψ)` and `A_k(Dˣ, K₁(𝔫), ψ)` coincide. -/
theorem trace_cuspFormsChar_eq_trace_definiteQuatFormsChar
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ) :
    LinearMap.trace ℂ (CuspFormsChar (k : ℤ) 𝔫 ψ)
      ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ hf)) =
    LinearMap.trace ℂ (DefiniteQuatFormsChar D e k 𝔫 ψ)
      ((quatConvLin D (QuatWeight.parallel k) (D.K1Quat e 𝔫)
          (isQuatTestFn_pullback D e k 𝔫 hφ)).restrict
        (fun _ hf ↦ quatConvOp_pullback_mem_definiteQuatFormsChar D e hφ hf)) := by
  by_cases hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 → 0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k
  · choose rep hrep using fun c : NarrowRayClassGroup 𝔫 ↦ rayClassMk_surjective (narrowRayModulus 𝔫) c
    let φ' := gl2Conv (K1 𝔫) (charProjTestFn 𝔫 ψ rep) φ
    have hconv := isGL2TestFn_gl2Conv (isGL2TestFn_charProjTestFn 𝔫 ψ rep) hφ
    have hodd' : SupportedOnOddDet v₀ φ' := fun g hg ↦ by
      have hex : ∃ x y, charProjTestFn 𝔫 ψ rep x ≠ 0 ∧ φ y ≠ 0 ∧ x * y = g := by
        by_contra hnone; push Not at hnone; apply hg
        have hz (q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) : charProjTestFn 𝔫 ψ rep q.out * φ (q.out⁻¹ * g) = 0 := by
          by_contra hq; simp only [mul_eq_zero, not_or] at hq; exact hnone q.out (q.out⁻¹ * g) hq.1 hq.2 (by simp)
        simp [φ', gl2Conv, hz]
      obtain ⟨x, y, hx, hy, rfl⟩ := hex; rw [HasOddDetOrd, detOrdAt_mul]; exact (supportedOnEvenDet_charProjTestFn v₀ 𝔫 ψ rep x hx).add_odd (hodd y hy)
    calc LinearMap.trace ℂ (CuspFormsChar (k : ℤ) 𝔫 ψ) _
        = LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫)) ((gl2ConvLin (K1 𝔫) hconv).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hconv hf)) :=
          trace_cuspFormsChar_eq_trace_cuspForms_charProj ψ rep hrep hφ hconv
      _ = ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ' c' :=
          (gl2_bergman_trace_eq_ellipticSum (two_le_finrank_of_definite_split D hdef e) hk 𝔫 hZ v₀ hconv hodd').2
      _ = ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits), quatOrbitalTerm D k (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ') c :=
          elliptic_orbital_sum_eq_quat_orbital_sum D hdef e hk 𝔫 hZ v₀ hconv hodd'
      _ = LinearMap.trace ℂ (DefiniteQuatForms D (QuatWeight.parallel k) (D.K1Quat e 𝔫))
            ((quatConvLin D (QuatWeight.parallel k) (D.K1Quat e 𝔫) (isQuatTestFn_pullback D e k 𝔫 hconv)).restrict
              (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D _ _ (isQuatTestFn_pullback D e k 𝔫 hconv) hf)) :=
          (trace_quatConvOp_eq_orbitalSum D hdef k (D.K1Quat e 𝔫) (isOpen_K1Quat D e 𝔫) (isCompact_K1Quat D e 𝔫)
            (fun _ hγ ↦ weightRep_centerUnitsIn_eq_one D e hk 𝔫 hZ hγ) (isQuatTestFn_pullback D e k 𝔫 hconv)).2.symm
      _ = LinearMap.trace ℂ (DefiniteQuatFormsChar D e k 𝔫 ψ) _ :=
          (trace_definiteQuatFormsChar_eq_trace_definiteQuatForms_charProj D hdef e (by omega : 2 ≤ k) ψ rep hrep hφ hconv).symm
  · push Not at hZ; obtain ⟨ε, hεK, hneg, hk_odd⟩ := hZ
    have := cuspFormsChar_subsingleton_of_not_hZ 𝔫 ψ hεK hneg hk_odd
    have := definiteQuatFormsChar_subsingleton_of_not_hZ D e hk 𝔫 ψ hεK hneg hk_odd
    trans 0
    · exact (congrArg (LinearMap.trace ℂ _) (Subsingleton.elim _ 0)).trans (map_zero _)
    · exact ((congrArg (LinearMap.trace ℂ _) (Subsingleton.elim _ 0)).trans (map_zero _)).symm

end Lib.HilbertGalois
