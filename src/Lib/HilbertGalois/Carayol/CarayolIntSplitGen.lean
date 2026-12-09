module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticTrace
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCentral

/-!
# Integral `c_w`-Shifted Split-Place Hecke Generators & Words

Defines `CarayolIntSplitGen`, the integral `c_w`-shifted coset representatives `carayolIntGenElem`
(`c_w * h_L` and `c_w^2 * h_S`), their `H^{ν+1}(A^ν)` eigenvalues `carayolIntGenEig`
(`(p^f)^{-M_det} * χ₀(c_w) * lam * a_T v` and square times `a_S v`), and word products
`carayolIntWordElem`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Split-place Hecke generator augmented with its residue prime power `p^f` and split root `b`
defining the integral central scalar `c_w = carayolCentralScalar`. -/
structure CarayolIntSplitGen (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v₁ : New.FinPlace F)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (a_T a_S : New.FinPlace F → ℂ) where
  gen : CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S
  p : ℕ
  f : ℕ
  hp : p.Prime
  hq : (gen.w.below F).q = p ^ f
  b : ℤ
  hdvd : (p : 𝓞 (cmCompositum F d)) ∣
    (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))
  hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
    (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))
  hmem : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ gen.w.asIdeal

/-- Coset index type for an integral split-place Hecke generator. -/
def CarayolIntGenIdx {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (g : CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) : Type :=
  if g.gen.isT then CarayolDim1Subspace (g.gen.w.below F) else Unit

instance CarayolIntGenIdx.instFinite {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (g : CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) : Finite (CarayolIntGenIdx g) := by
  unfold CarayolIntGenIdx; split_ifs <;> infer_instance

/-- Integral `c_w`-shifted Hecke coset representative (`c_w * h_L` or `c_w^2 * h_S`) in `G'(𝔸_f)`. -/
def carayolIntGenElem {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (g : CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) : CarayolIntGenIdx g → carayolSimilAdelic D d :=
  let c := carayolCentralScalar D (f := g.f) g.hp g.hdvd g.hcop
  if h : g.gen.isT then fun i ↦
    c * carayolSimilCosetElem g.gen.w g.gen.hstar g.gen.φ_v
      (cast (by simp [CarayolIntGenIdx, h]) i)
  else fun _ ↦ c ^ 2 * carayolSimilS g.gen.w g.gen.hstar g.gen.φ_v

/-- `H^{ν+1}(A^ν)` eigenvalue `(p^f)^{-M_det} * χ₀(c_w) * lam * a_T v` (or square times `a_S v`). -/
def carayolIntGenEig {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (w : QuatWeight F) (g : CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) : ℂ :=
  let M_det : ℤ := ∑ τ : InfinitePlace F, w.detPow τ
  let c_id := carayolCentralIdele (F := F) (d := d) g.hp g.b (g.p ^ g.f) (pow_pos g.hp.pos g.f)
  let θ_c : ℂ := ((g.p ^ g.f : ℂ) ^ (-M_det)) * (χ₀ c_id : ℂ)
  let lam : ℂ := ((χ₀ (New.locIdele (star g.gen.w) (New.uniformizer (star g.gen.w))))⁻¹ : ℂˣ)
  if g.gen.isT then θ_c * lam * a_T (g.gen.w.below F)
  else (θ_c * lam) ^ 2 * a_S (g.gen.w.below F)

/-- Product index type for a word `L : List σ`. -/
def CarayolIntWordIdx {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) : List σ → Type
  | [] => Unit
  | s :: L => CarayolIntGenIdx (gen s) × CarayolIntWordIdx gen L

instance CarayolIntWordIdx.instFinite {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) : ∀ L, Finite (CarayolIntWordIdx gen L)
  | [] => by unfold CarayolIntWordIdx; infer_instance
  | s :: L => by
      have := CarayolIntWordIdx.instFinite gen L
      unfold CarayolIntWordIdx; infer_instance

/-- Integral adelic shift element for a word `L : List σ`. -/
def carayolIntWordElem {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) :
    ∀ L : List σ, CarayolIntWordIdx gen L → carayolSimilAdelic D d
  | [], _ => 1
  | s :: L, p => carayolIntGenElem (gen s) p.1 * carayolIntWordElem gen L p.2

end Lib.HilbertGalois.Carayol
