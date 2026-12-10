module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactor
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsUp
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
import Mathlib.Tactic.Lemma

/-!
# Global twisted base-change trace equality `Tr(B · P(A) | V) = c * Tr(σ ∘ B' · P(A') | S_k(F₀))`

Combines `QuadBaseChangeTraceOps` (`V = QuadBCSubspace`), `QuadBaseChangeTraceTestFn` (trace to
orbital sums) and `QuadBaseChangeTraceFactor` (global orbital matching) to prove the global trace
equality up to a nonzero constant `c` independent of the word.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Index type for `σ`-invariant base-change Hecke generators on `F₀ = quadExtField F d`. -/
inductive QuadBCGen (d ℓ : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Type
  | splitTAdd (v : New.FinPlace F) (hv : ¬ v.asIdeal ∣ 𝔫.1) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | splitTMul (v : New.FinPlace F) (hv : ¬ v.asIdeal ∣ 𝔫.1) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | splitUAdd (v : New.FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | splitUMul (v : New.FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | nonSplitT (w : New.FinPlace (quadExtField F d)) (hw : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1)

/-- Action of a `QuadBCGen` generator on `AdelicFn (quadExtField F d)`. -/
def quadBCGenOpUp (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    QuadBCGen F d ℓ 𝔫 → (AdelicFn (quadExtField F d) →ₗ[ℂ] AdelicFn (quadExtField F d))
  | .splitTAdd _ _ w₁ w₂ => heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁) + heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂)
  | .splitTMul _ _ w₁ w₂ => (heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁)).comp (heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂))
  | .splitUAdd _ _ w₁ w₂ => heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁) + heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂)
  | .splitUMul _ _ w₁ w₂ => (heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁)).comp (heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂))
  | .nonSplitT w _ => heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w)

/-- Matching base-field operator on `AdelicFn F` for each valid `QuadBCGen` generator. -/
def quadBCGenOpDown (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    QuadBCGen F d ℓ 𝔫 → (AdelicFn F →ₗ[ℂ] AdelicFn F)
  | .splitTAdd v _ _ _ => (2 : ℂ) • heckeT (k : ℤ) 𝔫 (primeIdeal0 v)
  | .splitTMul v _ _ _ => (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeT (k : ℤ) 𝔫 (primeIdeal0 v))
  | .splitUAdd v _ _ _ => (2 : ℂ) • heckeU (k : ℤ) 𝔫 (primeIdeal0 v)
  | .splitUMul v _ _ _ => (heckeU (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeU (k : ℤ) 𝔫 (primeIdeal0 v))
  | .nonSplitT w _ =>
      let v := w.below F
      if w.q = v.q then heckeT (k : ℤ) 𝔫 (primeIdeal0 v)
      else (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)) -
        ((2 : ℂ) * charOnIdeal χ v.asIdeal * (v.q : ℂ) ^ (k - 1)) • LinearMap.id

/-- Validity predicate for a `QuadBCGen` generator. -/
def QuadBCGen.IsValid {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} : QuadBCGen F d ℓ 𝔫 → Prop
  | .splitTAdd v _ w₁ w₂ | .splitTMul v _ w₁ w₂
  | .splitUAdd v _ w₁ w₂ | .splitUMul v _ w₁ w₂ =>
      w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂ ∧ w₁.q = v.q ∧ w₂.q = v.q
  | .nonSplitT w _ =>
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w

/-- Translation of `QuadBCGen` to the operator-side index type `QBCGen`. -/
def QuadBCGen.toQBC {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} : QuadBCGen F d ℓ 𝔫 → QBCGen F d ℓ 𝔫
  | .splitTAdd v hv w₁ w₂ => .splitTAdd v hv w₁ w₂
  | .splitTMul v hv w₁ w₂ => .splitTMul v hv w₁ w₂
  | .splitUAdd v hv w₁ w₂ => .splitUAdd v hv w₁ w₂
  | .splitUMul v hv w₁ w₂ => .splitUMul v hv w₁ w₂
  | .nonSplitT w hw => .nonSplitT w hw

omit [NumberField.IsTotallyReal F] in
lemma QuadBCGen.isValid_toQBC {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (g : QuadBCGen F d ℓ 𝔫)
    (hg : g.IsValid) : (g.toQBC F).IsValid := by
  cases g <;> exact hg

omit [NumberField.IsTotallyReal F] in
lemma qbcGenOpDown_toQBC (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (g : QuadBCGen F d ℓ 𝔫) : qbcGenOpDown F d ℓ k 𝔫 χ (g.toQBC F) = quadBCGenOpDown F d ℓ k 𝔫 χ g := by
  cases g <;> rfl

omit [NumberField.IsTotallyReal F] in
lemma qbcGenOpUp_toQBC (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (g : QuadBCGen F d ℓ 𝔫) :
    qbcGenOpUp F d ℓ k 𝔫 (g.toQBC F) = quadBCGenOpUp F d ℓ k 𝔫 g := by
  cases g <;> rfl

/-- **Global Twisted Base-Change Trace Equality** (`[F : ℚ] ≥ 2`, odd `k ≥ 3`, `d` prime with
`d ≡ 1 mod 8`, `hZ` central-unit parity, `v₀ ∣ ℓ ∣ 𝔫` split as `w₁ w₂`): there is a nonzero
fiber constant `c : ℂ` (`c = 2` or `2^r`) such that for every word `L` in valid `QuadBCGen`
generators, `Tr(U_{v₀}² · ∏ opDown | V) = c * Tr(σ ∘ U_{w₁} U_{w₂} · ∏ opUp | S_k(F₀))`. -/
theorem trace_quadBaseChange_word_eq
    (hg : 2 ≤ Module.finrank ℚ F) (ℓ d k : ℕ) [Fact ℓ.Prime]
    (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v₀ : New.FinPlace F) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (w₁ w₂ : New.FinPlace (quadExtField F d)) (hw_ne : w₁ ≠ w₂)
    (hw₁ : w₁.below F = v₀) (hw₂ : w₂.below F = v₀)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (hw₁q : w₁.q = v₀.q) (hw₂q : w₂.q = v₀.q) :
    ∃ (V : Submodule ℂ (AdelicFn F)) (_ : FiniteDimensional ℂ V)
      (opDown : {g : QuadBCGen F d ℓ 𝔫 // g.IsValid} → Module.End ℂ V)
      (opUp : {g : QuadBCGen F d ℓ 𝔫 // g.IsValid} →
        Module.End ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)))
      (c : ℂ),
      c ≠ 0 ∧
      CuspFormsChar (k : ℤ) 𝔫 χ ≤ V ∧
      (∀ (g : {g : QuadBCGen F d ℓ 𝔫 // g.IsValid}) (x : V),
        x.1 ∈ CuspFormsChar (k : ℤ) 𝔫 χ → (opDown g x).1 = quadBCGenOpDown F d ℓ k 𝔫 χ g.1 x.1) ∧
      (∀ (g : {g : QuadBCGen F d ℓ 𝔫 // g.IsValid})
        (y : CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)),
        (opUp g y).1 = quadBCGenOpUp F d ℓ k 𝔫 g.1 y.1) ∧
      (∀ g₁ g₂, Commute (opDown g₁) (opDown g₂)) ∧
      (∀ g₁ g₂, Commute (opUp g₁) (opUp g₂)) ∧
      (∀ g, Commute ((quadSigmaAction F d).restrict
          (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)) (opUp g)) ∧
      (∀ (L : List {g : QuadBCGen F d ℓ 𝔫 // g.IsValid}),
        let g₀ : {g : QuadBCGen F d ℓ 𝔫 // g.IsValid} :=
          ⟨.splitUMul v₀ hv₀ w₁ w₂, ⟨hw_ne, hw₁, hw₂, hwσ, hw₁q, hw₂q⟩⟩
        LinearMap.trace ℂ V (opDown g₀ * (L.map opDown).prod) =
        c * LinearMap.trace ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ))
          (((quadSigmaAction F d).restrict
            (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)) *
            (opUp g₀ * (L.map opUp).prod))) := by
  classical
  choose rep₀ hrep₀ using fun c : NarrowRayClassGroup (quadExtLevel F d 𝔫) ↦
    rayClassMk_surjective (narrowRayModulus (quadExtLevel F d 𝔫)) c
  have hv₀_dvd : v₀.asIdeal ∣ 𝔫.1 := hℓ v₀ hv₀
  have hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid :=
    ⟨hw_ne, hw₁, hw₂, hwσ, hw₁q, hw₂q⟩
  obtain ⟨c_bc, hc_bc, hmatch⟩ := quadBC_ellipticSum_match F hg hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq
    hsplit_n χ rep₀ hrep₀ hv₀_dvd hv₀ hg₀
  let toQ : {g : QuadBCGen F d ℓ 𝔫 // g.IsValid} → {g : QBCGen F d ℓ 𝔫 // g.IsValid} :=
    fun g ↦ ⟨g.1.toQBC F, g.1.isValid_toQBC F g.2⟩
  let opD := qbcOpDown F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ (ℓ := ℓ)
  let opU := qbcOpUp F k 𝔫 χ (d := d) (ℓ := ℓ)
  refine ⟨QuadBCSubspace F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀,
    finiteDimensional_quadBCSubspace F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀,
    fun g ↦ opD (toQ g), fun g ↦ opU (toQ g), c_bc, hc_bc,
    cuspFormsChar_le_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hrep₀,
    fun g x hx ↦ ?_, fun g y ↦ ?_,
    fun g₁ g₂ ↦ qbcOpDown_comm F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ (toQ g₁) (toQ g₂),
    fun g₁ g₂ ↦ qbcOpUp_comm F k 𝔫 χ (toQ g₁) (toQ g₂),
    fun g ↦ qbcOpUp_comm_sigma F k hd h2 hσ 𝔫 χ (toQ g), fun L ↦ ?_⟩
  · change (opD (toQ g) x).1 = _
    rw [qbcOpDown_apply_of_mem_cuspFormsChar F (by omega) hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀
      (toQ g) x hx, qbcGenOpDown_toQBC]
  · change qbcGenOpUp F d ℓ k 𝔫 (g.1.toQBC F) y.1 = _
    rw [qbcGenOpUp_toQBC]
  · have hD : (L.map fun g ↦ opD (toQ g)) = (L.map toQ).map opD := by
      rw [List.map_map]; rfl
    have hU : (L.map fun g ↦ opU (toQ g)) = (L.map toQ).map opU := by
      rw [List.map_map]; rfl
    dsimp only
    rw [hD, hU]
    refine ((trace_qbcOpDown_word_eq_ellipticSum F hg hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq hsplit_n
      χ rep₀ hrep₀ hv₀_dvd hv₀ hg₀ (L.map toQ)).trans (hmatch (L.map toQ))).trans ?_
    exact congrArg (c_bc * ·) (trace_qbcOpUp_word_eq_twistedEllipticSum F hg hd hd8 h2 hσ hk_odd hk3
      𝔫 hZ χ rep₀ hrep₀ hv₀_dvd hv₀ hg₀ (L.map toQ)).symm

end Lib.HilbertGalois
