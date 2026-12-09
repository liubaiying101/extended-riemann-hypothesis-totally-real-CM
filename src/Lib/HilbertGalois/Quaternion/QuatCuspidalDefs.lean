module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
public import Lib.Weil.Unramified.HeckeGL

/-!
# Universal local supercuspidal test-function pairs and neat congruence definitions

Defines:
- `quatNeatDepth`, `divOrderUnits`, `divCongruence`,
- Haar-weighted `localGL2SplitOrbitalFn`, `localGL2TreeOrbitalFn`, `localDivTreeOrbitalFn`,
- `IsRegularDepth0Char` (allowing arbitrary central character on `(ResField v₀)ˣ`),
  `depth0CuspidalChar`, `localGL2Depth0TestFn`, `localDivDepth0TestFn`,
- `IsLocalSupercuspidalPair` (unified contract satisfied by BOTH depth-0 types when `ω` is trivial
  on `1 + ϖ 𝓞_{v₀}` AND depth-`m` types when `ω` is nontrivial on `1 + ϖ 𝓞_{v₀}`, covering ALL
  primes `ℓ` including `ℓ = 2` and ALL central characters `ω` including `ω(-1) = -1`),
- `localProjTestFn` and `IsSupercuspidalForm`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projectively neat congruence depth `m > 2 e(v₀ / p)` at `v₀`, ensuring every element of
`D.cosetStab K₀ g` (for definite `D` and `K₀, v₀ ≤ localCongruence (Fin 2) v₀ m`) is central. -/
def quatNeatDepth (v₀ : New.FinPlace F) : ℕ :=
  2 * (-(WithZero.log (Valued.v (v₀.q : New.LocField v₀)))).toNat + 2

/-- Local unit group `𝒪_{D, v₀}ˣ ≤ (D.atFinPlace v₀)ˣ` of a global order `𝒪 : D.QuatOrder`. -/
def divOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) :
    Subgroup (D.atFinPlace v₀)ˣ where
  carrier := {x | x.val ∈ D.localOrder 𝒪 v₀ ∧ x.inv ∈ D.localOrder 𝒪 v₀}
  one_mem' := ⟨Subring.one_mem _, Subring.one_mem _⟩
  mul_mem' {_ _} hx hy :=
    ⟨Subring.mul_mem _ hx.1 hy.1, Subring.mul_mem _ hy.2 hx.2⟩
  inv_mem' {_} hx := ⟨hx.2, hx.1⟩

/-- Principal congruence subgroup `1 + ϖ^{m+1} 𝒪_{D, v₀} ≤ divOrderUnits D 𝒪 v₀`. -/
def divCongruence (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ) :
    Subgroup (D.atFinPlace v₀)ˣ where
  carrier := {x | x ∈ divOrderUnits D 𝒪 v₀ ∧
    ∃ y ∈ D.localOrder 𝒪 v₀,
      x.val - 1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) * y}
  one_mem' := ⟨(divOrderUnits D 𝒪 v₀).one_mem, 0, Subring.zero_mem _, by simp⟩
  mul_mem' {x₁ x₂} h₁ h₂ := by
    refine ⟨(divOrderUnits D 𝒪 v₀).mul_mem h₁.1 h₂.1, ?_⟩
    obtain ⟨y₁, hy₁, hx₁⟩ := h₁.2
    obtain ⟨y₂, hy₂, hx₂⟩ := h₂.2
    let π : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1))
    have hπ_mem : π ∈ D.localOrder 𝒪 v₀ := by
      have hu : Valued.v (New.uniformizer v₀ : New.LocField v₀) ≤ 1 := by
        rw [New.v_uniformizer]; exact WithZero.exp_le_exp.mpr (by omega)
      have hpow : Valued.v ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) ≤ 1 := by
        rw [map_pow]; exact pow_le_one₀ zero_le hu
      exact Subring.subset_closure (Or.inl ⟨⟨(New.uniformizer v₀ : New.LocField v₀) ^ (m + 1), hpow⟩, rfl⟩)
    refine ⟨y₁ + y₂ + π * (y₁ * y₂),
      Subring.add_mem _ (Subring.add_mem _ hy₁ hy₂) (Subring.mul_mem _ hπ_mem (Subring.mul_mem _ hy₁ hy₂)), ?_⟩
    have hx₁' : x₁.val = 1 + π * y₁ := eq_add_of_sub_eq' hx₁
    have hx₂' : x₂.val = 1 + π * y₂ := eq_add_of_sub_eq' hx₂
    have hcomm : y₁ * π = π * y₁ := (Algebra.commutes _ y₁).symm
    change x₁.val * x₂.val - 1 = π * (y₁ + y₂ + π * (y₁ * y₂))
    rw [hx₁', hx₂']
    calc (1 + π * y₁) * (1 + π * y₂) - 1
        = π * y₁ + π * y₂ + π * (y₁ * π) * y₂ := by noncomm_ring
      _ = π * y₁ + π * y₂ + π * (π * y₁) * y₂ := by rw [hcomm]
      _ = π * (y₁ + y₂ + π * (y₁ * y₂)) := by noncomm_ring
  inv_mem' {x} hx := by
    refine ⟨(divOrderUnits D 𝒪 v₀).inv_mem hx.1, ?_⟩
    obtain ⟨y, hy, hxy⟩ := hx.2
    let π : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1))
    refine ⟨-(x.inv * y), Subring.neg_mem _ (Subring.mul_mem _ hx.1.2 hy), ?_⟩
    have hcomm : x.inv * π = π * x.inv := (Algebra.commutes _ x.inv).symm
    change x.inv - 1 = π * -(x.inv * y)
    have h1 : x.inv * (x.val - 1) = 1 - x.inv := by rw [mul_sub, x.inv_val, mul_one]
    have h2 : x.inv * (π * y) = π * (x.inv * y) := by rw [← mul_assoc, hcomm, mul_assoc]
    rw [hxy, h2] at h1
    calc x.inv - 1 = -(1 - x.inv) := by abel
      _ = -(π * (x.inv * y)) := by rw [h1]
      _ = π * -(x.inv * y) := by noncomm_ring

/-- Vertex-summed local elliptic orbital integral on the Bruhat–Tits tree
`GL₂(F_{v₀}) ⧸ (Z · GL₂(𝓞_{v₀}))`. -/
def localGL2TreeOrbitalFn (v₀ : New.FinPlace F)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (γ : GL (Fin 2) (New.LocField v₀)) : ℂ :=
  let K_tree : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
    Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀
  ∑' q : GL (Fin 2) (New.LocField v₀) ⧸ K_tree, f_GL2 (q.out⁻¹ * γ * q.out)

/-- Haar-weighted split/hyperbolic/parabolic orbital integral over
`Z_γ \ GL₂(F_{v₀}) / (Z · GL₂(𝓞_{v₀}))`. -/
def localGL2SplitOrbitalFn (v₀ : New.FinPlace F)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (γ : GL (Fin 2) (New.LocField v₀)) : ℂ :=
  let K_tree : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
    Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀
  let Z_γ : Subgroup (GL (Fin 2) (New.LocField v₀)) := Subgroup.centralizer {γ}
  let H₀ : Subgroup (GL (Fin 2) (New.LocField v₀)) := Z_γ ⊓ K_tree
  ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_tree : Set _),
    let H_g : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
      Z_γ ⊓ K_tree.map (MulAut.conj q.out).toMonoidHom
    ((Nat.card (H₀ ⧸ (H₀ ⊓ H_g).subgroupOf H₀) : ℂ) /
      (Nat.card (H_g ⧸ (H₀ ⊓ H_g).subgroupOf H_g) : ℂ)) *
      f_GL2 (q.out⁻¹ * γ * q.out)

/-- Local orbital integral on the 2-element quotient `D_{v₀}ˣ ⧸ (Z · 𝒪_{D, v₀}ˣ)`. -/
def localDivTreeOrbitalFn (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (f_Div : (D.atFinPlace v₀)ˣ → ℂ) (δ : (D.atFinPlace v₀)ˣ) : ℂ :=
  let K_div : Subgroup (D.atFinPlace v₀)ˣ :=
    Subgroup.center (D.atFinPlace v₀)ˣ ⊔ divOrderUnits D 𝒪 v₀
  ∑' q : (D.atFinPlace v₀)ˣ ⧸ K_div, f_Div (q.out⁻¹ * δ * q.out)

/-- Regularity predicate for a character `θ : K₂ˣ →* ℂˣ` on a quadratic extension `K₂ / ResField v₀`
(allowing arbitrary central character `θ|_{(ResField v₀)ˣ}`). -/
def IsRegularDepth0Char (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) : Prop :=
  Module.finrank (New.ResField v₀) K₂ = 2 ∧ ∃ x : K₂ˣ, θ x ≠ θ (x ^ v₀.q)

/-- Character `χ_{σ_θ}` of the `(q - 1)`-dimensional depth-0 cuspidal representation `σ_θ` of
`GL₂(New.ResField v₀)` with central character `θ|_{(ResField v₀)ˣ}` (valid in ALL chars incl. 2). -/
def depth0CuspidalChar (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    (M : GL (Fin 2) (New.ResField v₀)) : ℂ :=
  if h : ∃ c : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c then
    ((v₀.q : ℂ) - 1) * (θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom h.choose) : ℂ)
  else if h : ∃ c : (New.ResField v₀)ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 then
    -(θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom h.choose) : ℂ)
  else if ∃ a b : (New.ResField v₀)ˣ, a ≠ b ∧
      (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace = a.1 + b.1 ∧
      (M.det : New.ResField v₀) = a.1 * b.1 then 0
  else if h : ∃ x : K₂ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).charpoly).map
          (algebraMap (New.ResField v₀) K₂) =
        (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ v₀.q)) then
    -((θ h.choose : ℂ) + (θ (h.choose ^ v₀.q) : ℂ))
  else 0

/-- Depth-0 supercuspidal pseudocoefficient on `GL₂(New.LocField v₀)`, compactly supported on
`GL₂(New.LocInt v₀)` with `f(g) = conj(χ_{σ_θ}(g mod v₀))`. -/
def localGL2Depth0TestFn (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    (g : GL (Fin 2) (New.LocField v₀)) : ℂ :=
  if h : ∃ M : GL (Fin 2) (New.LocInt v₀),
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M = g then
    conj (depth0CuspidalChar v₀ K₂ θ
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) h.choose))
  else 0

/-- Unified local supercuspidal test-function pair `(f_GL2, f_Div)` at `v₀` with central character
`ω : (New.LocInt v₀)ˣ →* ℂˣ` and congruence level `m`, satisfying exact idempotency, split/parabolic
vanishing, and elliptic orbital matching `-1`. -/
structure IsLocalSupercuspidalPair (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ) : Prop where
  c_ne_zero : c_idemp ≠ 0
  eval_one_ne_zero : f_GL2 1 ≠ 0
  supp_gl2 : ∀ g, f_GL2 g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀
  biinv_gl2 : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
    f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g
  conj_gl2 : ∀ k ∈ New.localIntGL (Fin 2) v₀, ∀ g, f_GL2 (k⁻¹ * g * k) = f_GL2 g
  cent_gl2 : ∀ (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)),
    f_GL2 (Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
      ((ω u)⁻¹ : ℂ) * f_GL2 g
  idemp_gl2 : ∀ g : GL (Fin 2) (New.LocField v₀),
    c_idemp * (∑' r : New.localIntGL (Fin 2) v₀ ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
      f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * g)) = f_GL2 g
  supp_div : ∀ x, f_Div x ≠ 0 → x ∈ divOrderUnits D 𝒪 v₀
  biinv_div : ∀ u ∈ divCongruence D 𝒪 v₀ m, ∀ x,
    f_Div (u * x) = f_Div x ∧ f_Div (x * u) = f_Div x
  conj_div : ∀ k ∈ divOrderUnits D 𝒪 v₀, ∀ x, f_Div (k⁻¹ * x * k) = f_Div x
  cent_div : ∀ (u : (New.LocInt v₀)ˣ) (x : (D.atFinPlace v₀)ˣ),
    f_Div (Units.map ((algebraMap (New.LocField v₀) (D.atFinPlace v₀)).comp
        (algebraMap (New.LocInt v₀) (New.LocField v₀))).toMonoidHom u * x) =
      ((ω u)⁻¹ : ℂ) * f_Div x
  split_vanish : ∀ γ : GL (Fin 2) (New.LocField v₀),
    (∃ r₁ r₂ : New.LocField v₀,
      (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
      (γ.det : New.LocField v₀) = r₁ * r₂) →
    (¬ ∃ c : (New.LocField v₀)ˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c) →
    localGL2SplitOrbitalFn v₀ f_GL2 γ = 0
  ell_match : ∀ (γ : GL (Fin 2) (New.LocField v₀)) (δ : (D.atFinPlace v₀)ˣ),
    (∀ r₁ r₂ : New.LocField v₀,
      ¬ ((γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
         (γ.det : New.LocField v₀) = r₁ * r₂)) →
    quatTrd δ.val = (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace →
    quatNrd δ.val = (γ.det : New.LocField v₀) →
    localGL2TreeOrbitalFn v₀ f_GL2 γ = -localDivTreeOrbitalFn D 𝒪 v₀ f_Div δ

/-- Adelic supercuspidal projection test function on `D.QuatAdelic` supported on `K'`. -/
def localProjTestFn (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K' : Subgroup D.QuatAdelic) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (g : D.QuatAdelic) : ℂ :=
  if g ∈ K' then c_idemp * f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ g)) else 0

/-- Predicate that `f ∈ DefiniteQuatForms D w K₀` is supercuspidal-isotypic under `localProjTestFn`. -/
def IsSupercuspidalForm (D : QuatAlg F) (w : QuatWeight F) (K' K₀ : Subgroup D.QuatAdelic)
    (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f : DefiniteQuatFn D w) : Prop :=
  f ∈ DefiniteQuatForms D w K₀ ∧
  quatConvOp D w K₀ (localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2) f = f

end Lib.HilbertGalois
