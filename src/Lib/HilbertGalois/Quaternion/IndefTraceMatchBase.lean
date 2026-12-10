module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.IndefWeightInner
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma norm_unit_eq_one_or_neg_one (ε : (𝓞 F)ˣ) :
    Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 ∨ Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := by
  rw [show Algebra.norm ℚ ((ε : 𝓞 F) : F) = (Algebra.norm ℤ (ε : 𝓞 F) : ℚ) by
    simpa using (Algebra.coe_norm_int (ε : 𝓞 F)).symm]
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]

omit [IsTotallyReal F] in
lemma diagEmb_scalar_eq_scalarGL (ε : (𝓞 F)ˣ) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) =
      scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagEmb, scalarGL, Matrix.GeneralLinearGroup.coe_scalar,
      IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]

omit [IsTotallyReal F] in
lemma exists_ringOfIntegers_unit_of_scalar_mem_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰)
    {a : Fˣ} (ha : Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ gl2CenterUnitsIn 𝔫) :
    ∃ ε : (𝓞 F)ˣ, Units.map (algebraMap (𝓞 F) F).toMonoidHom ε = a ∧
      scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 := by
  have hK : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) ∈ K1 𝔫 := ha.2
  have hint := mem_range_integralGL_iff.mp
    (((level1_mono (K := F) (le_top : 𝔫.1 ≤ ⊤)).trans (level1_top F).le) hK)
  have ha1 : algebraMap F 𝔸ᶠ[𝓞 F, F] (a : F) ∈ integralAdeles (𝓞 F) F := by
    simpa [diagEmb, Matrix.GeneralLinearGroup.coe_scalar] using hint.1 0 0
  have ha2 : algebraMap F 𝔸ᶠ[𝓞 F, F] ((a⁻¹ : Fˣ) : F) ∈ integralAdeles (𝓞 F) F := by
    have h2 := hint.2 0 0
    have hinv : (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a))⁻¹ =
        diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹) := by rw [← map_inv, ← map_inv]
    have h00 : (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((a⁻¹ : Fˣ) : F) := by
      simp [-map_inv, -Units.val_inv_eq_inv_val, diagEmb, Matrix.GeneralLinearGroup.coe_scalar]
    rw [hinv] at h2; rwa [h00] at h2
  obtain ⟨ε₁, hε₁⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (a : F)).mp ha1
  obtain ⟨ε₂, hε₂⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) ((a⁻¹ : Fˣ) : F)).mp ha2
  let ε : (𝓞 F)ˣ := ⟨ε₁, ε₂,
    FaithfulSMul.algebraMap_injective (𝓞 F) F (by rw [map_mul, map_one, hε₁, hε₂, Units.mul_inv]),
    FaithfulSMul.algebraMap_injective (𝓞 F) F (by rw [map_mul, map_one, hε₁, hε₂, Units.inv_mul])⟩
  have hεF : Units.map (algebraMap (𝓞 F) F).toMonoidHom ε = a := Units.ext hε₁
  exact ⟨ε, hεF, by rwa [← hεF, diagEmb_scalar_eq_scalarGL] at hK⟩

lemma symMatrix_diagonal {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    symMatrix n (Matrix.diagonal fun _ : Fin 2 ↦ c) = c ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  have hmon : MvPolynomial.monomial (symExp n j) (1 : R) =
      MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have heval : symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.monomial (symExp n j) (1 : R)) =
      MvPolynomial.monomial (symExp n j) (c ^ n) := by
    rw [hmon, map_mul, map_pow, map_pow,
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom], mul_pow, mul_pow,
      show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
          (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1) * c ^ j.1) * (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
        simp only [map_mul, map_pow]; ring,
      ← pow_add, show n - j.1 + j.1 = n by omega, ← hmon, MvPolynomial.C_mul_monomial, mul_one]
  simp only [symMatrix, heval, MvPolynomial.coeff_monomial, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : j = i
  · subst hij; simp
  · simp [show symExp n j ≠ symExp n i from fun h ↦ hij (Fin.ext (by
      simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)), Ne.symm hij]

lemma indefCentralCompat_parallel (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (e : AdelicSplitIso D) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k) :
    IndefCentralCompat D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) := by
  intro a ha
  obtain ⟨ε, rfl, hεK⟩ := exists_ringOfIntegers_unit_of_scalar_mem_gl2CenterUnitsIn 𝔫
    ((adelicSplitIso_centerUnitsIn_iff D e 𝔫 a).mp ha)
  let aF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
  have hnorm_pow : ((Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) : ℂ) ^ (k - 2) = 1 := by
    rcases hZ ε hεK with hpos | ⟨m, hm⟩
    · rcases norm_unit_eq_one_or_neg_one ε with h1 | hm1 <;> [simp [h1]; linarith]
    · have hev : Even (k - 2) := ⟨m - 1, by omega⟩
      rcases norm_unit_eq_one_or_neg_one ε with h1 | hm1 <;> [simp [h1]; simp [hm1, hev.neg_one_pow]]
  have hprod : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) =
      ((realEmb τ₀ ((ε : 𝓞 F) : F) : ℂ) ^ ((2 : ℤ) - 2 * (0 : ℤ) - (k : ℤ))) := by
    have hfull : (realEmb τ₀ ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) = 1 := by
      have hp : (∏ τ : {x : InfinitePlace F // ¬ x ≠ τ₀}, (realEmb τ.1 ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2)) =
          (realEmb τ₀ ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) :=
        Finset.prod_eq_single (a := (⟨τ₀, not_not.mpr rfl⟩ : {x : InfinitePlace F // ¬ x ≠ τ₀}))
          (fun ⟨_, hτ⟩ _ hne ↦ absurd (Subtype.ext (not_ne_iff.mp hτ)) hne)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [← hp, mul_comm,
        Fintype.prod_subtype_mul_prod_subtype (fun τ ↦ τ ≠ τ₀)
          (fun τ ↦ (realEmb τ ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2)),
        Finset.prod_pow, ← Complex.ofReal_prod, prod_realEmb_eq_norm', ← hnorm_pow]
    have hne : (realEmb τ₀ ((ε : 𝓞 F) : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero))
    have hinv : (realEmb τ₀ ((ε : 𝓞 F) : F) : ℂ) ^ ((2 : ℤ) - 2 * (0 : ℤ) - (k : ℤ)) *
        (realEmb τ₀ ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) = 1 := by
      rw [← zpow_natCast _ (k - 2), ← zpow_add₀ hne, show ((2 : ℤ) - 2 * 0 - k) + ((k - 2 : ℕ) : ℤ) = 0 by omega,
        zpow_zero]
    exact mul_left_cancel₀ (pow_ne_zero (k - 2) hne) (hfull.trans (by rw [← hinv, mul_comm]))
  have hgl (τ : InfinitePlace F) :
      (D.toGL2Complex τ (D.centerUnitsHom aF)).val = Matrix.diagonal fun _ : Fin 2 ↦ τ.embedding (aF : F) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [QuatAlg.toGL2Complex, QuatAlg.centerUnitsHom, quatMap, quatComplexSplit]
  refine LinearMap.ext fun v ↦ funext fun idx ↦ ?_
  dsimp only [QuatWeight.parallel] at v idx ⊢
  change _ = (∑ idx' : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (k - 2 + 1),
    (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((D.toGL2Complex τ.1 (D.centerUnitsHom aF)).det.val) ^ (0 : ℤ)) *
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        symMatrix (k - 2) (D.toGL2Complex τ.1 (D.centerUnitsHom aF)).val (idx τ) (idx' τ)) * v idx')
  have hterm (idx' : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (k - 2 + 1)) :
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((D.toGL2Complex τ.1 (D.centerUnitsHom aF)).det.val) ^ (0 : ℤ)) *
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          symMatrix (k - 2) (D.toGL2Complex τ.1 (D.centerUnitsHom aF)).val (idx τ) (idx' τ)) * v idx' =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        if idx' τ = idx τ then (realEmb τ.1 ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) else 0) * v idx' := by
    simp only [zpow_zero, Finset.prod_const_one, one_mul]; congr 1
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [hgl, symMatrix_diagonal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp [eq_comm, aF, realEmb, InfinitePlace.embedding_of_isReal_apply]
  simp_rw [hterm]
  rw [Finset.sum_eq_single idx (fun idx' _ hne ↦ by
      obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (ite_eq_right hτ), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ idx) h)]
  simp only [↓reduceIte, hprod]; rfl

def genDoubleCoset {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (Q : Subgroup H) :
    Setoid A where
  r g₁ g₂ := ∃ (t : Q) (u : K), g₂ = ι t.1 * g₁ * u.1
  iseqv := ⟨fun g ↦ ⟨1, 1, by simp⟩,
    fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
    fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦ ⟨t₂ * t₁, u₁ * u₂, by rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

def genStabCard {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (Z Q : Subgroup H)
    (g : A) : ℕ :=
  let S : Subgroup H := Q ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι
  Nat.card (S ⧸ Z.subgroupOf S)

omit [IsTotallyReal F] in
lemma genStabCard_eq_of_equiv {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A)
    (Z Q : Subgroup H) (hZ_conj : ∀ q ∈ Q, ∀ z ∈ Z, q * z * q⁻¹ ∈ Z) {g₁ g₂ : A}
    (h : (genDoubleCoset ι K Q).r g₁ g₂) : genStabCard ι K Z Q g₁ = genStabCard ι K Z Q g₂ := by
  obtain ⟨t, u, hg⟩ := h
  let S₁ := Q ⊓ (K.map (MulAut.conj g₁).toMonoidHom).comap ι
  let S₂ := Q ⊓ (K.map (MulAut.conj g₂).toMonoidHom).comap ι
  have hmem {s : H} : s ∈ S₂ ↔ t.1⁻¹ * s * t.1 ∈ S₁ := by
    simp only [S₁, S₂, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine and_congr
      ⟨fun hs ↦ Q.mul_mem (Q.mul_mem (Q.inv_mem t.2) hs) t.2,
       fun hs ↦ by simpa [mul_assoc] using Q.mul_mem (Q.mul_mem t.2 hs) (Q.inv_mem t.2)⟩
      ⟨fun ⟨k, hk, hks⟩ ↦ ⟨u.1 * k * u.1⁻¹, K.mul_mem (K.mul_mem u.2 hk) (K.inv_mem u.2),
        by rw [map_mul, map_mul, map_inv, ← hks, hg]; group⟩,
       fun ⟨k, hk, hks⟩ ↦ ⟨u.1⁻¹ * k * u.1, K.mul_mem (K.mul_mem (K.inv_mem u.2) hk) u.2,
        by rw [hg, show ι s = ι t.1 * (g₁ * k * g₁⁻¹) * (ι t.1)⁻¹ from by
          rw [hks, map_mul, map_mul, map_inv]; group]; group⟩⟩
  let toFun : S₂ → S₁ := fun s ↦ ⟨t.1⁻¹ * s.1 * t.1, hmem.mp s.2⟩
  let invFun : S₁ → S₂ := fun s ↦ ⟨t.1 * s.1 * t.1⁻¹, hmem.mpr (by simp [mul_assoc])⟩
  exact (Nat.card_congr (α := S₂ ⧸ Z.subgroupOf S₂) (β := S₁ ⧸ Z.subgroupOf S₁)
    { toFun := Quotient.map' toFun fun s₁ s₂ hs ↦ QuotientGroup.leftRel_apply.mpr
        (by have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S₂ := QuotientGroup.leftRel_apply.mp hs
            simpa [Subgroup.mem_subgroupOf, toFun, mul_assoc] using hZ_conj t.1⁻¹ (Q.inv_mem t.2) _ hs')
      invFun := Quotient.map' invFun fun s₁ s₂ hs ↦ QuotientGroup.leftRel_apply.mpr
        (by have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S₁ := QuotientGroup.leftRel_apply.mp hs
            simpa [Subgroup.mem_subgroupOf, invFun, mul_assoc] using hZ_conj t.1 t.2 _ hs')
      left_inv q := by induction q using Quotient.inductionOn' with | h s =>
        exact congrArg QuotientGroup.mk (Subtype.ext (by simp [toFun, invFun, mul_assoc]))
      right_inv q := by induction q using Quotient.inductionOn' with | h s =>
        exact congrArg QuotientGroup.mk (Subtype.ext (by simp [toFun, invFun, mul_assoc])) }).symm

omit [IsTotallyReal F] in
lemma proj_doubleCoset_finite_iff {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A)
    (P T : Subgroup H) (hTP : T ≤ P) (hfin_PT : Finite (P ⧸ T.subgroupOf P)) (f : A → ℂ)
    (hf_inv : ∀ g₁ g₂, (genDoubleCoset ι K P).r g₁ g₂ → f g₁ = f g₂) :
    Set.Finite {q : Quotient (genDoubleCoset ι K P) | f q.out ≠ 0} ↔
      Set.Finite {r : Quotient (genDoubleCoset ι K T) | f r.out ≠ 0} := by
  let π : Quotient (genDoubleCoset ι K T) → Quotient (genDoubleCoset ι K P) :=
    Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨⟨t.1, hTP t.2⟩, u, h⟩
  have hπ_mk (r) : π r = Quotient.mk (genDoubleCoset ι K P) r.out := congrArg π (Quotient.out_eq r).symm
  have hπ_val (r) : f r.out = f (π r).out :=
    hf_inv _ _ (Quotient.exact ((hπ_mk r).symm.trans (Quotient.out_eq (π r)).symm))
  have hfib (q) : Set.Finite {r | π r = q} := by
    refine (Set.finite_range fun c : P ⧸ T.subgroupOf P ↦
      Quotient.mk (genDoubleCoset ι K T) (ι (c.out⁻¹ : P).1 * q.out)).subset fun r hr ↦ ?_
    obtain ⟨p, u, hp⟩ := Quotient.exact ((Quotient.out_eq q).trans (hr.symm.trans (hπ_mk r)))
    let c : P ⧸ T.subgroupOf P := QuotientGroup.mk p⁻¹
    have hmem : p * c.out ∈ T.subgroupOf P := by
      simpa [mul_assoc] using QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
    exact ⟨c, (Quotient.sound (s := genDoubleCoset ι K T) ⟨⟨(p * c.out).1⁻¹, T.inv_mem hmem⟩, u⁻¹, by
      dsimp; rw [hp]; simp only [map_mul, map_inv, mul_assoc]; group⟩).symm.trans (Quotient.out_eq r)⟩
  refine ⟨fun hP ↦ (show {r | f r.out ≠ 0} = ⋃ q ∈ {q | f q.out ≠ 0}, {r | π r = q} from by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun hr ↦ ⟨π r, hπ_val r ▸ hr, rfl⟩, fun ⟨q, hq, hr⟩ ↦ by rwa [hπ_val, hr]⟩) ▸
      hP.biUnion fun q _ ↦ hfib q,
    fun hT ↦ (hT.image π).subset fun q hq ↦ ⟨Quotient.mk _ q.out, by
      change f (Quotient.mk (genDoubleCoset ι K T) q.out).out ≠ 0
      rwa [hπ_val, show π (Quotient.mk (genDoubleCoset ι K T) q.out) = q from Quotient.out_eq q],
      Quotient.out_eq q⟩⟩


end Lib.HilbertGalois
