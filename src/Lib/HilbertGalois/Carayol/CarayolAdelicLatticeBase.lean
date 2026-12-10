module

public import Lib.HilbertGalois.Carayol.CarayolSignaturePos
import Lib.HilbertGalois.Carayol.ExistsCarayolPEL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Adelic `𝒪_B`-lattices `Λ_g ⊆ B` and full-rank period lattices `Λ_{z,g} ⊆ ℂ^{4g}`

Decomposes `B = D ⊗_F E_d` along the `F`-basis `(1, √-d)` of `E_d = F(√-d)` (`carayolPart₀`,
`carayolPart₁ : B → D`), defines the `g`-translated integral lattice `carayolRatLattice 𝒪 d g ⊆ B`
(`g ∈ Dˣ(𝔸_F^f)`) as the `𝓞 E_d`-span of `{x ∈ B | ∀ v, (part₀ x)_v g_v⁻¹, (part₁ x)_v g_v⁻¹ ∈
D.localOrder 𝒪 v}`, and proves:
* closure under left multiplication by `𝓞 E_d` and `𝒪.carrier`,
* right `K`-invariance for `K ≤ D.adelicOrderUnits 𝒪`,
* left `Dˣ`-equivariance `x ∈ Λ_{γ g} ↔ x · γ⁻¹ ∈ Λ_g`,
* `New.IsFullRankLattice` for the embedded period lattice `carayolPeriodLattice z g ⊆ ℂ^{4g}`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section CMDecomposition

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- The `F`-rational real part `(y + star y) / 2` of `y ∈ cmCompositum F d` (`d ≡ 3 [MOD 4]`),
extracted as an element of `F`. -/
def cmRealPart (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (y : cmCompositum F d) : F :=
  Classical.epsilon fun c : F ↦ algebraMap F (cmCompositum F d) c = (y + star y) / 2

/-- The `F`-rational imaginary part `(y - star y) / (2 √-d)` of `y ∈ cmCompositum F d`,
extracted as an element of `F`. -/
def cmImagPart (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (y : cmCompositum F d) : F :=
  Classical.epsilon fun c : F ↦
    algebraMap F (cmCompositum F d) c = (y - star y) / (2 * sqrtNegDGen F d)

/-- First `D`-component of `x ∈ B = D ⊗_F E_d` along `E_d = F ⊕ F · √-d`. -/
def carayolPart0 {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (x : carayolAlg D (cmCompositum F d)) : D.Carrier :=
  ⟨cmRealPart d x.re, cmRealPart d x.imI, cmRealPart d x.imJ, cmRealPart d x.imK⟩

/-- Second `D`-component of `x ∈ B = D ⊗_F E_d` along `E_d = F ⊕ F · √-d`. -/
def carayolPart1 {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (x : carayolAlg D (cmCompositum F d)) : D.Carrier :=
  ⟨cmImagPart d x.re, cmImagPart d x.imI, cmImagPart d x.imJ, cmImagPart d x.imK⟩

/-- Base `g`-translated `ℤ`-lattice in `B`: elements whose two `D`-components satisfy
`(part₀ x)_v · g_v, (part₁ x)_v · g_v ∈ D.localOrder 𝒪 v` at every finite place `v` of `F`. -/
def carayolBaseLattice {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (g : D.QuatAdelic) :
    Set (carayolAlg D (cmCompositum F d)) :=
  {x | ∀ v : New.FinPlace F,
    quatMap (algebraMap F (New.LocField v)) (carayolPart0 d x) *
      ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ D.localOrder 𝒪 v ∧
    quatMap (algebraMap F (New.LocField v)) (carayolPart1 d x) *
      ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ D.localOrder 𝒪 v}

/-- `𝓞 E_d`-stable adelic rational lattice `Λ_g ⊆ B` attached to `(𝒪, d, g)`. -/
def carayolRatLattice {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (g : D.QuatAdelic) :
    Submodule ℤ (carayolAlg D (cmCompositum F d)) :=
  (Submodule.span (𝓞 (cmCompositum F d)) (carayolBaseLattice 𝒪 d g)).restrictScalars ℤ

/-- Standard `4g`-dimensional `FinComplexSpace` `InfinitePlace F → Fin 2 → Fin 2 → ℂ` modeling
the complex tangent space of a Carayol PEL abelian variety. -/
abbrev carayolTangentSpace (F : Type) [Field F] [NumberField F] : Type :=
  InfinitePlace F → Fin 2 → Fin 2 → ℂ

/-- Archimedean embedding `B → carayolTangentSpace F` composed with the `z`-dependent
complex tangent equivalence `carayolTangentMap τ₀ sgn z`. -/
def carayolPeriodMap {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (sgn : InfinitePlace F → ℝ) (z : UpperHalfPlane)
    (x : carayolAlg D (cmCompositum F d)) : carayolTangentSpace F :=
  fun τ i j ↦ carayolTangentMap τ₀ sgn z (carayolRealEmb F d e₀ x) τ i j

/-- The period lattice `Λ_{z, g} ⊆ carayolTangentSpace F` of the Carayol torus at `(z, g)`. -/
def carayolPeriodLattice {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (sgn : InfinitePlace F → ℝ) (z : UpperHalfPlane) (g : D.QuatAdelic) :
    Submodule ℤ (carayolTangentSpace F) :=
  Submodule.span ℤ (carayolPeriodMap d e₀ sgn z '' (carayolRatLattice 𝒪 d g : Set _))

end CMDecomposition

section LatticeProperties

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma cmCompositum_exists_decomp (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (y : cmCompositum F d) :
    ∃ a b : F, y = algebraMap F (cmCompositum F d) a +
      algebraMap F (cmCompositum F d) b * sqrtNegDGen F d := by
  let E := cmCompositum F d; let v : Fin 2 → E := ![1, sqrtNegDGen F d]
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have hlin : LinearIndependent F v := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have h0 : algebraMap F E (c 0) + algebraMap F E (c 1) * sqrtNegDGen F d = 0 := by
      simpa [v, Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by_contra fun hne ↦ by
      have hc1E : algebraMap F E (c 1) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hne
      have hgen : sqrtNegDGen F d = algebraMap F E (-c 0 / c 1) := by
        rw [map_div₀, map_neg]; exact eq_div_of_mul_eq hc1E (by linear_combination h0)
      have hsq : (algebraMap F E (-c 0 / c 1)) ^ 2 = -(d : E) := by rw [← hgen, sqrtNegDGen_sq]
      let τ : InfinitePlace F := InfinitePlace.mk (Classical.choice (inferInstance : Nonempty (F →+* ℂ)))
      have hre : (Lib.HilbertModularForms.realEmb τ (-c 0 / c 1)) ^ 2 = -(d : ℝ) := by
        have h := congrArg (fun z : ℂ ↦ z.re) (congrArg (cmEmbAt F d τ) hsq)
        rw [map_pow, (cmEmbAt_spec d τ).1, ← Complex.ofReal_pow, Complex.ofReal_re,
          map_neg, map_natCast] at h
        simpa using h
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      linarith [sq_nonneg (Lib.HilbertModularForms.realEmb τ (-c 0 / c 1))]
    have hc0 : c 0 = 0 := (algebraMap F E).injective (by simpa [hc1] using h0)
    intro i; fin_cases i <;> assumption
  have htop : Submodule.span F (Set.range v) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, cmCompositum_finrank_eq_two F hd])
  let b : Module.Basis (Fin 2) F E := Module.Basis.mk hlin htop.ge
  have hb := b.sum_repr y
  refine ⟨b.repr y 0, b.repr y 1, ?_⟩
  simpa [b, v, Fin.sum_univ_two, Algebra.smul_def] using hb.symm

omit [NumberField.IsTotallyReal F] in
private lemma sqrtNegDGen_ne_zero (d : ℕ) [Fact (d % 4 = 3)] : sqrtNegDGen F d ≠ 0 := fun h ↦
  (Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega) : (d : cmCompositum F d) ≠ 0)
    (neg_eq_zero.mp (by simpa [h] using (sqrtNegDGen_sq F d).symm))

lemma cmPart_spec (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (y : cmCompositum F d) :
    algebraMap F (cmCompositum F d) (cmRealPart d y) = (y + star y) / 2 ∧
    algebraMap F (cmCompositum F d) (cmImagPart d y) = (y - star y) / (2 * sqrtNegDGen F d) := by
  have hs_ne := sqrtNegDGen_ne_zero (F := F) d
  obtain ⟨a, b, rfl⟩ := cmCompositum_exists_decomp d y
  have hstar : star (algebraMap F (cmCompositum F d) a + algebraMap F (cmCompositum F d) b * sqrtNegDGen F d) =
      algebraMap F (cmCompositum F d) a - algebraMap F (cmCompositum F d) b * sqrtNegDGen F d := by
    simp only [star_add, star_mul', cmCompositum_star_algebraMap, cmCompositum_star_sqrtNegDGen]; ring
  exact ⟨Classical.epsilon_spec (p := fun c : F ↦ algebraMap F (cmCompositum F d) c = _) ⟨a, by rw [hstar]; ring⟩,
    Classical.epsilon_spec (p := fun c : F ↦ algebraMap F (cmCompositum F d) c = _) ⟨b, by rw [hstar]; field_simp [hs_ne]; ring⟩⟩

lemma cmPart_eq_of_decomp (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (a b : F) :
    cmRealPart d (algebraMap F (cmCompositum F d) a + algebraMap F (cmCompositum F d) b * sqrtNegDGen F d) = a ∧
    cmImagPart d (algebraMap F (cmCompositum F d) a + algebraMap F (cmCompositum F d) b * sqrtNegDGen F d) = b := by
  have hs_ne := sqrtNegDGen_ne_zero (F := F) d
  set y := algebraMap F (cmCompositum F d) a + algebraMap F (cmCompositum F d) b * sqrtNegDGen F d
  have hstar : star y = algebraMap F (cmCompositum F d) a - algebraMap F (cmCompositum F d) b * sqrtNegDGen F d := by
    simp only [y, star_add, star_mul', cmCompositum_star_algebraMap, cmCompositum_star_sqrtNegDGen]; ring
  obtain ⟨hre, him⟩ := cmPart_spec d y
  have hinj := (algebraMap F (cmCompositum F d)).injective
  exact ⟨hinj (by rw [hre, hstar]; ring), hinj (by rw [him, hstar]; field_simp [hs_ne]; ring)⟩

/-- Every `y ∈ cmCompositum F d` satisfies `y = cmRealPart d y + cmImagPart d y * √-d` with
unique `F`-coefficients. -/
theorem cmRealPart_add_cmImagPart (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (y : cmCompositum F d) :
    y = algebraMap F (cmCompositum F d) (cmRealPart d y) +
      algebraMap F (cmCompositum F d) (cmImagPart d y) * sqrtNegDGen F d := by
  obtain ⟨hre, him⟩ := cmPart_spec d y; rw [hre, him]; field_simp [sqrtNegDGen_ne_zero (F := F) d]; ring

lemma carayolPart_decomp {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (x : carayolAlg D (cmCompositum F d)) :
    x = quatMap (algebraMap F (cmCompositum F d)) (carayolPart0 d x) +
      sqrtNegDGen F d • quatMap (algebraMap F (cmCompositum F d)) (carayolPart1 d x) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolPart0, carayolPart1, quatMap, smul_eq_mul, mul_comm (sqrtNegDGen F d), ← cmRealPart_add_cmImagPart]

lemma carayolPart_eq_of_decomp {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (p₀ p₁ : D.Carrier) :
    carayolPart0 d (quatMap (algebraMap F (cmCompositum F d)) p₀ +
        sqrtNegDGen F d • quatMap (algebraMap F (cmCompositum F d)) p₁) = p₀ ∧
    carayolPart1 d (quatMap (algebraMap F (cmCompositum F d)) p₀ +
        sqrtNegDGen F d • quatMap (algebraMap F (cmCompositum F d)) p₁) = p₁ := by
  refine ⟨QuaternionAlgebra.ext ?_ ?_ ?_ ?_, QuaternionAlgebra.ext ?_ ?_ ?_ ?_⟩ <;>
    simp only [carayolPart0, carayolPart1, quatMap, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      smul_eq_mul, mul_comm (sqrtNegDGen F d)] <;>
    first | exact (cmPart_eq_of_decomp d _ _).1 | exact (cmPart_eq_of_decomp d _ _).2

/-- Exact decomposition `x = part0 x + part1 x * √-d` and right `D`-linearity of `carayolPart0`,
`carayolPart1`. -/
theorem carayolPart_right_mul {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (x : carayolAlg D (cmCompositum F d)) (q : D.Carrier) :
    carayolPart0 d (x * quatMap (algebraMap F (cmCompositum F d)) q) = carayolPart0 d x * q ∧
    carayolPart1 d (x * quatMap (algebraMap F (cmCompositum F d)) q) = carayolPart1 d x * q := by
  have hx : x * quatMap (algebraMap F (cmCompositum F d)) q =
      quatMap (algebraMap F (cmCompositum F d)) (carayolPart0 d x * q) +
        sqrtNegDGen F d • quatMap (algebraMap F (cmCompositum F d)) (carayolPart1 d x * q) := by
    conv_lhs => rw [carayolPart_decomp d x]
    rw [add_mul, smul_mul_assoc, ← map_mul, ← map_mul]
  rw [hx]; exact carayolPart_eq_of_decomp d _ _

private lemma carayolPart_left_mul {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (q : D.Carrier) (x : carayolAlg D (cmCompositum F d)) :
    carayolPart0 d (quatMap (algebraMap F (cmCompositum F d)) q * x) = q * carayolPart0 d x ∧
    carayolPart1 d (quatMap (algebraMap F (cmCompositum F d)) q * x) = q * carayolPart1 d x := by
  have hx : quatMap (algebraMap F (cmCompositum F d)) q * x =
      quatMap (algebraMap F (cmCompositum F d)) (q * carayolPart0 d x) +
        sqrtNegDGen F d • quatMap (algebraMap F (cmCompositum F d)) (q * carayolPart1 d x) := by
    conv_lhs => rw [carayolPart_decomp d x]
    rw [mul_add, mul_smul_comm, ← map_mul, ← map_mul]
  rw [hx]; exact carayolPart_eq_of_decomp d _ _

/-- `carayolRatLattice 𝒪 d g` is closed under left multiplication by `𝓞 (cmCompositum F d)` and
by `𝒪.carrier`. -/
theorem carayolRatLattice_left_stable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)] (g : D.QuatAdelic) :
    (∀ (r : 𝓞 (cmCompositum F d)) (x : carayolAlg D (cmCompositum F d)),
      x ∈ carayolRatLattice 𝒪 d g → (r : cmCompositum F d) • x ∈ carayolRatLattice 𝒪 d g) ∧
    (∀ (a : D.Carrier), a ∈ 𝒪.carrier → ∀ x ∈ carayolRatLattice 𝒪 d g,
      quatMap (algebraMap F (cmCompositum F d)) a * x ∈ carayolRatLattice 𝒪 d g) := by
  refine ⟨fun r x hx ↦ (Submodule.span _ _).smul_mem r hx, fun a ha x hx ↦ ?_⟩
  change x ∈ Submodule.span (𝓞 (cmCompositum F d)) (carayolBaseLattice 𝒪 d g) at hx
  change quatMap (algebraMap F (cmCompositum F d)) a * x ∈ Submodule.span (𝓞 (cmCompositum F d)) (carayolBaseLattice 𝒪 d g)
  refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span fun v ↦ ?_)
    (by simp) (fun _ _ _ _ hx' hy' ↦ by rw [mul_add]; exact add_mem hx' hy')
    (fun r y _ hy' ↦ by
      change quatMap (algebraMap F (cmCompositum F d)) a * ((r : cmCompositum F d) • y) ∈ _
      rw [mul_smul_comm]; exact (Submodule.span _ _).smul_mem r hy') hx
  have hmul := carayolPart_left_mul d a y
  have ha_loc : quatMap (algebraMap F (New.LocField v)) a ∈ D.localOrder 𝒪 v := Subring.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  rw [hmul.1, hmul.2, map_mul, map_mul, mul_assoc, mul_assoc]
  exact ⟨Subring.mul_mem _ ha_loc (hy v).1, Subring.mul_mem _ ha_loc (hy v).2⟩

/-- Right `K`-invariance of `carayolRatLattice 𝒪 d g` for `K ≤ D.adelicOrderUnits 𝒪`. -/
theorem carayolRatLattice_right_inv {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {K : Subgroup D.QuatAdelic} (hK : K ≤ D.adelicOrderUnits 𝒪)
    (g : D.QuatAdelic) {u : D.QuatAdelic} (hu : u ∈ K) :
    carayolRatLattice 𝒪 d (g * u) = carayolRatLattice 𝒪 d g := by
  let _ := ‹NumberField.IsTotallyReal F›; have hu' := hK hu
  have hbase : carayolBaseLattice 𝒪 d (g * u) = carayolBaseLattice 𝒪 d g := by
    ext x; refine forall_congr' fun v ↦ ?_
    have h1 : ((D.evalAt v (g * u) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        (D.evalAt v g : (D.atFinPlace v)ˣ).val * (D.evalAt v u : (D.atFinPlace v)ˣ).val := by simp [map_mul]
    have h2 : (D.evalAt v u : (D.atFinPlace v)ˣ).val * (D.evalAt v u⁻¹ : (D.atFinPlace v)ˣ).val = 1 := by
      rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ⟨fun ⟨h0, h1'⟩ ↦ ⟨by simpa [h1, mul_assoc, h2] using Subring.mul_mem _ h0 (hu' v).2,
        by simpa [h1, mul_assoc, h2] using Subring.mul_mem _ h1' (hu' v).2⟩,
      fun ⟨h0, h1'⟩ ↦ ⟨by simpa [h1, mul_assoc] using Subring.mul_mem _ h0 (hu' v).1,
        by simpa [h1, mul_assoc] using Subring.mul_mem _ h1' (hu' v).1⟩⟩
  simp only [carayolRatLattice, hbase]

/-- Left `Dˣ`-equivariance: `x ∈ Λ_{γ g} ↔ x * γ ∈ Λ_g` for every `γ : D.Carrierˣ`. -/
theorem carayolRatLattice_left_quat_iff {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (g : D.QuatAdelic) (γ : D.Carrierˣ) (x : carayolAlg D (cmCompositum F d)) :
    x ∈ carayolRatLattice 𝒪 d (D.diagEmb γ * g) ↔
      x * quatMap (algebraMap F (cmCompositum F d)) γ.val ∈
        carayolRatLattice 𝒪 d g := by
  let E := cmCompositum F d; let ι := algebraMap F E
  let Rγ : carayolAlg D E ≃ₗ[𝓞 E] carayolAlg D E :=
    { toFun y := y * quatMap ι γ.val, invFun y := y * quatMap ι (γ⁻¹ : D.Carrierˣ).val
      left_inv y := by dsimp; rw [mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, mul_one]
      right_inv y := by dsimp; rw [mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, mul_one]
      map_add' _ _ := add_mul _ _ _
      map_smul' r y := by change ((r : E) • y) * quatMap ι γ.val = (r : E) • (y * quatMap ι γ.val); rw [smul_mul_assoc] }
  have hbase (y : carayolAlg D E) :
      y ∈ carayolBaseLattice 𝒪 d (D.diagEmb γ * g) ↔ Rγ y ∈ carayolBaseLattice 𝒪 d g := by
    refine forall_congr' fun v ↦ ?_
    have hev : ((D.evalAt v (D.diagEmb γ * g) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        quatMap (algebraMap F (New.LocField v)) γ.val * (D.evalAt v g : (D.atFinPlace v)ˣ).val := by
      rw [map_mul, Units.val_mul]; congr 1
    have hmul := carayolPart_right_mul d y γ.val
    have hRy : Rγ y = y * quatMap ι γ.val := rfl
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hRy, hmul.1, hmul.2, hev, map_mul, map_mul, mul_assoc, mul_assoc]
  have him : ⇑(Rγ : carayolAlg D E →ₗ[𝓞 E] carayolAlg D E) '' carayolBaseLattice 𝒪 d (D.diagEmb γ * g) =
      carayolBaseLattice 𝒪 d g := by
    ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; exact (hbase z).mp hz,
      fun hy ↦ ⟨Rγ.symm y, (hbase _).mpr (by simpa using hy), Rγ.apply_symm_apply y⟩⟩
  change x ∈ Submodule.span (𝓞 E) (carayolBaseLattice 𝒪 d (D.diagEmb γ * g)) ↔
    Rγ x ∈ Submodule.span (𝓞 E) (carayolBaseLattice 𝒪 d g)
  rw [← him, ← Submodule.map_span]
  exact ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx; rwa [Rγ.injective hyx] at hy⟩

end LatticeProperties

end Lib.HilbertGalois.Carayol
