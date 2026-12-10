module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticTrace
public import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeOp
public import Lib.HilbertGalois.Carayol.CarayolGPrimeIwahori
import Lib.HilbertGalois.Carayol.CarayolGPrimeInv

/-!
# Right-Associated Powers, Word Reversal, and Dual Double-Coset Weight Inversion

Provides:
1. `powKernelRG'` and `gPrimeHeckeWeight_powRG'_eq_powG'`: exact `gPrimeHeckeWeight` equality
   between right- and left-associated `m`-fold product kernels.
2. `SplitGenIdxG'`, `gPrimeSplitGenFinset`, `gPrimeSplitGenCoeff`, `gPrimeSplitGenElem` (using
   `c_s s` when `isDual = false` and `(c_s s)⁻¹` when `isDual = true`).
3. `gPrimeHeckeWeight_word_reverse_inv` and `gPrimeStepKernelRaw_pow_inv`: full `m`-fold power
   weight inversion `W_{K_dual^m}(x) = W_{K_geom^m}(x⁻¹)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PowRightAssoc

/-- Right-associated `m`-fold index tuple for `powKernelRG'`. -/
def PowIdxRG' (ι : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => PowIdxRG' ι n × ι

/-- Right-associated `m`-fold product kernel `((I * ...) * I)` on `G'(𝔸_f)`. -/
def powKernelRG' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) :
    ∀ m : ℕ, Finset (PowIdxRG' ι m) × (PowIdxRG' ι m → ℂ) × (PowIdxRG' ι m → carayolSimilAdelic D d)
  | 0 => (({()} : Finset Unit), fun _ ↦ 1, fun _ ↦ 1)
  | m + 1 =>
    let k := powKernelRG' I a h m
    (k.1 ×ˢ I, fun p ↦ k.2.1 p.1 * a p.2, fun p ↦ k.2.2 p.1 * h p.2)

private def snocG' {ι : Type} : ∀ {m : ℕ}, PowIdxG' ι m → ι → PowIdxG' ι (m + 1)
  | 0, _, i => (i, ())
  | _ + 1, p, i => (p.1, snocG' p.2 i)

private def unsnocG' {ι : Type} : ∀ {m : ℕ}, PowIdxG' ι (m + 1) → PowIdxG' ι m × ι
  | 0, p => ((), p.1)
  | _ + 1, p => let q := unsnocG' p.2; ((p.1, q.1), q.2)

private def toPowG' {ι : Type} : ∀ {m : ℕ}, PowIdxRG' ι m → PowIdxG' ι m
  | 0, u => u
  | _ + 1, p => snocG' (toPowG' p.1) p.2

private def toPowRG' {ι : Type} : ∀ {m : ℕ}, PowIdxG' ι m → PowIdxRG' ι m
  | 0, u => u
  | _ + 1, p => let q := unsnocG' p; (toPowRG' q.1, q.2)

private lemma unsnocG'_snocG' {ι : Type} :
    ∀ {m : ℕ} (x : PowIdxG' ι m) (i : ι), unsnocG' (snocG' x i) = (x, i)
  | 0, (), _ => rfl
  | _ + 1, (_, x₂), i => by
    dsimp only [snocG', unsnocG']; rw [unsnocG'_snocG' x₂ i]

private lemma snocG'_unsnocG' {ι : Type} :
    ∀ {m : ℕ} (y : PowIdxG' ι (m + 1)), snocG' (unsnocG' y).1 (unsnocG' y).2 = y
  | 0, (_, ()) => rfl
  | _ + 1, (y₁, y₂) => by
    dsimp only [unsnocG', snocG']; rw [snocG'_unsnocG' y₂]

private lemma toPowRG'_toPowG' {ι : Type} :
    ∀ {m : ℕ} (p : PowIdxRG' ι m), toPowRG' (toPowG' p) = p
  | 0, () => rfl
  | _ + 1, (p₁, p₂) => by
    dsimp only [toPowG', toPowRG']; rw [unsnocG'_snocG', toPowRG'_toPowG' p₁]

private lemma toPowG'_toPowRG' {ι : Type} :
    ∀ {m : ℕ} (q : PowIdxG' ι m), toPowG' (toPowRG' q) = q
  | 0, () => rfl
  | _ + 1, q => by
    dsimp only [toPowRG', toPowG']; rw [toPowG'_toPowRG', snocG'_unsnocG']

private lemma snocG'_mem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) :
    ∀ {m : ℕ} (x : PowIdxG' ι m) (i : ι),
      snocG' x i ∈ (powKernelG' I a h (m + 1)).1 ↔ x ∈ (powKernelG' I a h m).1 ∧ i ∈ I
  | 0, (), i => Finset.mem_product.trans (by dsimp [snocG', powKernelG']; rw [and_comm])
  | n + 1, x, i => by
    have h1 : snocG' (m := n + 1) x i ∈ (powKernelG' I a h (n + 1 + 1)).1 ↔
        x.1 ∈ I ∧ snocG' x.2 i ∈ (powKernelG' I a h (n + 1)).1 := Finset.mem_product
    have h2 : x ∈ (powKernelG' I a h (n + 1)).1 ↔
        x.1 ∈ I ∧ x.2 ∈ (powKernelG' I a h n).1 := Finset.mem_product
    rw [h1, h2, snocG'_mem I a h x.2 i, and_assoc]

private lemma snocG'_a {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) :
    ∀ {m : ℕ} (x : PowIdxG' ι m) (i : ι),
      (powKernelG' I a h (m + 1)).2.1 (snocG' x i) = (powKernelG' I a h m).2.1 x * a i
  | 0, (), i => by simp [snocG', powKernelG']
  | n + 1, x, i =>
    calc (powKernelG' I a h (n + 1 + 1)).2.1 (snocG' (m := n + 1) x i)
        = a x.1 * (powKernelG' I a h (n + 1)).2.1 (snocG' x.2 i) := rfl
      _ = a x.1 * ((powKernelG' I a h n).2.1 x.2 * a i) := by rw [snocG'_a I a h x.2 i]
      _ = (powKernelG' I a h (n + 1)).2.1 x * a i := by dsimp only [powKernelG']; rw [mul_assoc]

private lemma snocG'_h {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) :
    ∀ {m : ℕ} (x : PowIdxG' ι m) (i : ι),
      (powKernelG' I a h (m + 1)).2.2 (snocG' x i) = (powKernelG' I a h m).2.2 x * h i
  | 0, (), i => by simp [snocG', powKernelG']
  | n + 1, x, i =>
    calc (powKernelG' I a h (n + 1 + 1)).2.2 (snocG' (m := n + 1) x i)
        = h x.1 * (powKernelG' I a h (n + 1)).2.2 (snocG' x.2 i) := rfl
      _ = h x.1 * ((powKernelG' I a h n).2.2 x.2 * h i) := by rw [snocG'_h I a h x.2 i]
      _ = (powKernelG' I a h (n + 1)).2.2 x * h i := by dsimp only [powKernelG']; rw [mul_assoc]

open Classical in
lemma gPrimeHeckeWeight_powRG'_eq_powG' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (m : ℕ)
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K (powKernelRG' I a h m).1 (powKernelRG' I a h m).2.1
        (powKernelRG' I a h m).2.2 x =
      gPrimeHeckeWeight D K (powKernelG' I a h m).1 (powKernelG' I a h m).2.1
        (powKernelG' I a h m).2.2 x := by
  have hmem : ∀ {n : ℕ} (p : PowIdxRG' ι n),
      p ∈ (powKernelRG' I a h n).1 → toPowG' p ∈ (powKernelG' I a h n).1 := by
    intro n; induction n with
    | zero => intro () _; exact Finset.mem_singleton_self ()
    | succ n ih =>
      intro (p₁, p₂) hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact (snocG'_mem I a h _ _).mpr ⟨ih p₁ hp1, hp2⟩
  have hmem_back : ∀ {n : ℕ} (q : PowIdxG' ι n),
      q ∈ (powKernelG' I a h n).1 → toPowRG' q ∈ (powKernelRG' I a h n).1 := by
    intro n; induction n with
    | zero => intro () _; exact Finset.mem_singleton_self ()
    | succ n ih =>
      intro q hq
      have hs := (snocG'_mem I a h (unsnocG' q).1 (unsnocG' q).2).mp
        (by rw [snocG'_unsnocG']; exact hq)
      exact Finset.mem_product.mpr ⟨ih _ hs.1, hs.2⟩
  have ha_eq : ∀ {n : ℕ} (p : PowIdxRG' ι n),
      (powKernelG' I a h n).2.1 (toPowG' p) = (powKernelRG' I a h n).2.1 p := by
    intro n; induction n with
    | zero => intro (); rfl
    | succ n ih =>
      intro (p₁, p₂); dsimp only [toPowG', powKernelRG']; rw [snocG'_a, ih p₁]
  have hh_eq : ∀ {n : ℕ} (p : PowIdxRG' ι n),
      (powKernelG' I a h n).2.2 (toPowG' p) = (powKernelRG' I a h n).2.2 p := by
    intro n; induction n with
    | zero => intro (); rfl
    | succ n ih =>
      intro (p₁, p₂); dsimp only [toPowG', powKernelRG']; rw [snocG'_h, ih p₁]
  unfold gPrimeHeckeWeight
  refine Finset.sum_bij (fun p _ ↦ toPowG' p) (fun p hp ↦ hmem p hp)
    (fun p₁ _ p₂ _ h12 ↦ by rw [← toPowRG'_toPowG' p₁, ← toPowRG'_toPowG' p₂, h12])
    (fun q hq ↦ ⟨toPowRG' q, hmem_back q hq, toPowG'_toPowRG' q⟩)
    fun p _ ↦ by rw [ha_eq p, hh_eq p]

end PowRightAssoc

section SigmaAndWordInv

open Classical in
private lemma gPrimeHeckeWeight_sigma_eval {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {J : Type*} (S : Finset J) (c : J → ℂ) {ι₀ : J → Type*}
    (I₀ : ∀ j, Finset (ι₀ j)) (a₀ : ∀ j, ι₀ j → ℂ) (h₀ : ∀ j, ι₀ j → carayolSimilAdelic D d)
    (y : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K (S.sigma I₀) (fun p ↦ c p.1 * a₀ p.1 p.2) (fun p ↦ h₀ p.1 p.2) y =
      ∑ j ∈ S, c j * gPrimeHeckeWeight D K (I₀ j) (a₀ j) (h₀ j) y := by
  simp only [gPrimeHeckeWeight, Finset.sum_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

open Classical in
lemma gPrimeHeckeWeight_sigma_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {J : Type*} (S : Finset J) (c : J → ℂ) {ι ι' : J → Type*}
    (I : ∀ j, Finset (ι j)) (I' : ∀ j, Finset (ι' j))
    (a : ∀ j, ι j → ℂ) (a' : ∀ j, ι' j → ℂ)
    (h : ∀ j, ι j → carayolSimilAdelic D d) (h' : ∀ j, ι' j → carayolSimilAdelic D d)
    (hinv : ∀ j ∈ S, ∀ x, gPrimeHeckeWeight D K (I' j) (a' j) (h' j) x =
      gPrimeHeckeWeight D K (I j) (a j) (h j) x⁻¹)
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K (S.sigma I') (fun p ↦ c p.1 * a' p.1 p.2) (fun p ↦ h' p.1 p.2) x =
      gPrimeHeckeWeight D K (S.sigma I) (fun p ↦ c p.1 * a p.1 p.2) (fun p ↦ h p.1 p.2) x⁻¹ := by
  rw [gPrimeHeckeWeight_sigma_eval K S c I' a' h' x,
    gPrimeHeckeWeight_sigma_eval K S c I a h x⁻¹]
  exact Finset.sum_congr rfl fun j hj ↦ congrArg (c j * ·) (hinv j hj x)

/-- Index type for one split-place Hecke generator `s` (`CarayolDim1Subspace` for `T`, `Unit` for `S`). -/
abbrev SplitGenIdxG' {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (s : σ) : Type :=
  if (gen s).isT then CarayolDim1Subspace ((gen s).w.below F) else Unit

/-- Finset of cosets for generator `s`. -/
def gPrimeSplitGenFinset {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (s : σ) : Finset (SplitGenIdxG' gen s) :=
  condCosetFinset (gen s).isT

/-- Scalar weights for generator `s` (`tw s` for `T`, `(tw s)^2` for `S`). -/
def gPrimeSplitGenCoeff {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (tw : σ → ℂ) (s : σ)
    (_ : SplitGenIdxG' gen s) : ℂ :=
  if (gen s).isT then tw s else (tw s) ^ 2

/-- Adelic shift elements in `G'(𝔸_f)` for generator `s`: `c_s s * h_L` / `(c_s s)^2 * h_S` when
`isDual = false`, and the inverse double-coset `(c_s s)⁻¹ * h_S⁻¹ * h_L` / `(c_s s)⁻² * h_S⁻¹` when `isDual = true`. -/
def gPrimeSplitGenElem {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (s : σ) :
    SplitGenIdxG' gen s → carayolSimilAdelic D d :=
  let cs := if isDual then (c_s s)⁻¹ else c_s s
  condCosetElem
    (fun L ↦ cs * (if isDual then (carayolSimilS (gen s).w (gen s).hstar (gen s).φ_v)⁻¹ *
        carayolSimilCosetElem (gen s).w (gen s).hstar (gen s).φ_v L
      else carayolSimilCosetElem (gen s).w (gen s).hstar (gen s).φ_v L))
    (cs ^ 2 * (if isDual then (carayolSimilS (gen s).w (gen s).hstar (gen s).φ_v)⁻¹
      else carayolSimilS (gen s).w (gen s).hstar (gen s).φ_v))
    (gen s).isT

private def snocW {σ : Type} {I₀ : σ → Type} {s : σ} :
    ∀ {L : List σ}, WordIdxG' I₀ L → I₀ s → WordIdxG' I₀ (L ++ [s])
  | [], _, i => (i, ())
  | _ :: _, p, i => (p.1, snocW p.2 i)

private def unsnocW {σ : Type} {I₀ : σ → Type} {s : σ} :
    ∀ {L : List σ}, WordIdxG' I₀ (L ++ [s]) → WordIdxG' I₀ L × I₀ s
  | [], p => ((), p.1)
  | _ :: _, p => let q := unsnocW p.2; ((p.1, q.1), q.2)

private lemma unsnocW_snocW {σ : Type} {I₀ : σ → Type} {s : σ} :
    ∀ {L : List σ} (x : WordIdxG' I₀ L) (i : I₀ s), unsnocW (snocW x i) = (x, i)
  | [], (), _ => rfl
  | _ :: _, (_, x₂), i => by dsimp only [snocW, unsnocW]; rw [unsnocW_snocW x₂ i]

private lemma snocW_unsnocW {σ : Type} {I₀ : σ → Type} {s : σ} :
    ∀ {L : List σ} (y : WordIdxG' I₀ (L ++ [s])), snocW (unsnocW y).1 (unsnocW y).2 = y
  | [], (_, ()) => rfl
  | _ :: _, (y₁, y₂) => by dsimp only [unsnocW, snocW]; rw [snocW_unsnocW y₂]

private lemma snocW_mem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d) (s : σ) :
    ∀ {L : List σ} (x : WordIdxG' I₀ L) (i : I₀ s),
      snocW x i ∈ (wordSumKernelG' I a h (L ++ [s])).1 ↔ x ∈ (wordSumKernelG' I a h L).1 ∧ i ∈ I s
  | [], (), i => Finset.mem_product.trans (by dsimp [snocW, wordSumKernelG']; rw [and_comm])
  | hd :: tail, x, i => by
    have h1 : snocW (L := hd :: tail) x i ∈ (wordSumKernelG' I a h (hd :: tail ++ [s])).1 ↔
        x.1 ∈ I hd ∧ snocW x.2 i ∈ (wordSumKernelG' I a h (tail ++ [s])).1 := Finset.mem_product
    have h2 : x ∈ (wordSumKernelG' I a h (hd :: tail)).1 ↔
        x.1 ∈ I hd ∧ x.2 ∈ (wordSumKernelG' I a h tail).1 := Finset.mem_product
    rw [h1, h2, snocW_mem I a h s x.2 i, and_assoc]

private lemma snocW_a {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d) (s : σ) :
    ∀ {L : List σ} (x : WordIdxG' I₀ L) (i : I₀ s),
      (wordSumKernelG' I a h (L ++ [s])).2.1 (snocW x i) = (wordSumKernelG' I a h L).2.1 x * a s i
  | [], (), i => by simp [snocW, wordSumKernelG']
  | hd :: tail, x, i =>
    calc (wordSumKernelG' I a h ((hd :: tail) ++ [s])).2.1 (snocW (L := hd :: tail) x i)
        = a hd x.1 * (wordSumKernelG' I a h (tail ++ [s])).2.1 (snocW x.2 i) := rfl
      _ = a hd x.1 * ((wordSumKernelG' I a h tail).2.1 x.2 * a s i) := by rw [snocW_a I a h s x.2 i]
      _ = (wordSumKernelG' I a h (hd :: tail)).2.1 x * a s i := by
          dsimp only [wordSumKernelG']; rw [mul_assoc]

private lemma snocW_h {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d) (s : σ) :
    ∀ {L : List σ} (x : WordIdxG' I₀ L) (i : I₀ s),
      (wordSumKernelG' I a h (L ++ [s])).2.2 (snocW x i) = (wordSumKernelG' I a h L).2.2 x * h s i
  | [], (), i => by simp [snocW, wordSumKernelG']
  | hd :: tail, x, i =>
    calc (wordSumKernelG' I a h ((hd :: tail) ++ [s])).2.2 (snocW (L := hd :: tail) x i)
        = h hd x.1 * (wordSumKernelG' I a h (tail ++ [s])).2.2 (snocW x.2 i) := rfl
      _ = h hd x.1 * ((wordSumKernelG' I a h tail).2.2 x.2 * h s i) := by rw [snocW_h I a h s x.2 i]
      _ = (wordSumKernelG' I a h (hd :: tail)).2.2 x * h s i := by
          dsimp only [wordSumKernelG']; rw [mul_assoc]

open Classical in
lemma gPrimeHeckeWeight_word_snoc {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d) (L : List σ) (s : σ) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K (wordSumKernelG' I a h (L ++ [s])).1
        (wordSumKernelG' I a h (L ++ [s])).2.1 (wordSumKernelG' I a h (L ++ [s])).2.2 x =
      gPrimeHeckeWeight D K ((wordSumKernelG' I a h L).1 ×ˢ I s)
        (fun p ↦ (wordSumKernelG' I a h L).2.1 p.1 * a s p.2)
        (fun p ↦ (wordSumKernelG' I a h L).2.2 p.1 * h s p.2) x := by
  unfold gPrimeHeckeWeight
  refine Finset.sum_bij (fun p _ ↦ unsnocW p)
    (fun p hp ↦ by
      have hs := (snocW_mem I a h s (unsnocW p).1 (unsnocW p).2).mp (by rw [snocW_unsnocW]; exact hp)
      exact Finset.mem_product.mpr hs)
    (fun p₁ _ p₂ _ h12 ↦ by rw [← snocW_unsnocW p₁, ← snocW_unsnocW p₂, h12])
    (fun q hq ↦ ⟨snocW q.1 q.2, (snocW_mem I a h s q.1 q.2).mpr (Finset.mem_product.mp hq),
      unsnocW_snocW q.1 q.2⟩)
    fun p _ ↦ by
      have ha : (wordSumKernelG' I a h (L ++ [s])).2.1 p =
          (wordSumKernelG' I a h L).2.1 (unsnocW p).1 * a s (unsnocW p).2 := by
        conv_lhs => rw [← snocW_unsnocW p]; rw [snocW_a]
      have hh : (wordSumKernelG' I a h (L ++ [s])).2.2 p =
          (wordSumKernelG' I a h L).2.2 (unsnocW p).1 * h s (unsnocW p).2 := by
        conv_lhs => rw [← snocW_unsnocW p]; rw [snocW_h]
      rw [ha, hh]

open Classical in
lemma gPrimeHeckeWeight_word_reverse_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s))
    (h_geom h_dual : ∀ s, I₀ s → carayolSimilAdelic D d)
    (hinv_s : ∀ s x, gPrimeHeckeWeight D K' (I s) (fun _ ↦ 1) (h_dual s) x =
      gPrimeHeckeWeight D K' (I s) (fun _ ↦ 1) (h_geom s) x⁻¹)
    (L : List σ) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K' (wordSumKernelG' I (fun _ _ ↦ 1) h_dual L.reverse).1
        (wordSumKernelG' I (fun _ _ ↦ 1) h_dual L.reverse).2.1
        (wordSumKernelG' I (fun _ _ ↦ 1) h_dual L.reverse).2.2 x =
      gPrimeHeckeWeight D K' (wordSumKernelG' I (fun _ _ ↦ 1) h_geom L).1
        (wordSumKernelG' I (fun _ _ ↦ 1) h_geom L).2.1
        (wordSumKernelG' I (fun _ _ ↦ 1) h_geom L).2.2 x⁻¹ := by
  induction L generalizing x with
  | nil =>
    simp only [List.reverse_nil, wordSumKernelG', gPrimeHeckeWeight, mul_one]
    simp [K'.inv_mem_iff]
  | cons s L ih =>
    rw [List.reverse_cons, gPrimeHeckeWeight_word_snoc]
    exact gPrimeHeckeWeight_comp_inv K' (I s) (wordSumKernelG' I (fun _ _ ↦ 1) h_geom L).1
      (I s) (wordSumKernelG' I (fun _ _ ↦ 1) h_dual L.reverse).1
      (fun _ ↦ 1) (wordSumKernelG' I (fun _ _ ↦ 1) h_geom L).2.1
      (fun _ ↦ 1) (wordSumKernelG' I (fun _ _ ↦ 1) h_dual L.reverse).2.1
      (h_geom s) (wordSumKernelG' I (fun _ _ ↦ 1) h_geom L).2.2
      (h_dual s) (wordSumKernelG' I (fun _ _ ↦ 1) h_dual L.reverse).2.2
      (hinv_s s) ih x

end SigmaAndWordInv

end Lib.HilbertGalois.Carayol
