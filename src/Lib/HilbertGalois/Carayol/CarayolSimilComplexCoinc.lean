module

public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Lib.HilbertGalois.Carayol.CarayolGammaBar
import Mathlib.Tactic.TypeStar

/-!
# Group-Theoretic Hecke Coincidences on `CarayolSimilCurve` and Torus Fixed-Point Counts

Pure-algebra halves of the `G'`-Hecke coincidence classification (`K3`/`K5`):
* `carayol_quotient_fixedPts_card`, `carayol_quotient_fixedPts_card_linear`,
  `carayol_pi_quotient_fixedPts_card`: fixed points of an endomorphism `f` with `f Λ ⊆ Λ` on
  `V ⧸ Λ` (and on Kuga–Sato powers `(V ⧸ Λ)^ν`) are counted by `Λ.relIndex (Λ.comap (1 - f))`.
* `carayol_similCurve_coincidence_iff`: `[(z, g)] = [(z, g t)]` in `CarayolSimilCurve` iff some
  `γ ∈ G'(ℚ)₊` fixes `z` with `γ g k = g t` (`k ∈ K'`).
* `carayol_similActUHP_fixed_classify`: a `γ ∈ G'(ℚ)₊` fixing `z ∈ ℍ` is `e • ι(d₀)` with
  `d₀ ∈ D⁺`, and `toGL2Real d₀` is either central or elliptic with fixed point `z`.
-/

@[expose] public section

noncomputable section

open CategoryTheory NumberField UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section FixedPoints

/-- Fixed points of `f` (with `f Λ ⊆ Λ`) on `V ⧸ Λ` are counted by `Λ.relIndex (Λ.comap (id - f))`. -/
theorem carayol_quotient_fixedPts_card {V : Type*} [AddCommGroup V] (Λ : AddSubgroup V)
    (f : V →+ V) (hf : Λ ≤ Λ.comap f) :
    Nat.card {x : V ⧸ Λ // QuotientAddGroup.map Λ Λ f hf x = x} =
      Λ.relIndex (Λ.comap (AddMonoidHom.id V - f)) := by
  set C := Λ.comap (AddMonoidHom.id V - f) with hC
  have hmemC (v : V) : v ∈ C ↔ v - f v ∈ Λ := by
    rw [hC, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
  let ψ : C →+ V ⧸ Λ := (QuotientAddGroup.mk' Λ).comp C.subtype
  have hker : ψ.ker = Λ.addSubgroupOf C := by
    ext c
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    exact QuotientAddGroup.eq_zero_iff _
  have hrange (x : V ⧸ Λ) : x ∈ ψ.range ↔ QuotientAddGroup.map Λ Λ f hf x = x := by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq, neg_add_eq_sub, ← hmemC]
    constructor
    · rintro ⟨⟨c, hc⟩, hcv⟩
      have hcv' : ((c : V) : V ⧸ Λ) = (v : V ⧸ Λ) := hcv
      rw [QuotientAddGroup.eq] at hcv'
      have hΛC : ∀ w ∈ Λ, w ∈ C := fun w hw ↦ (hmemC w).2 (Λ.sub_mem hw (hf hw))
      have hsum : v = c + (-c + v) := by abel
      rw [hsum]
      exact C.add_mem hc (hΛC _ hcv')
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have hcard : Nat.card (C ⧸ Λ.addSubgroupOf C) = Nat.card {x : V ⧸ Λ //
      QuotientAddGroup.map Λ Λ f hf x = x} := by
    rw [← hker]
    exact Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange ψ).toEquiv.trans
      (Equiv.subtypeEquivRight hrange))
  exact hcard.symm

/-- Linear form of `carayol_quotient_fixedPts_card` for `f : Module.End ℂ V`, matching the
`relIndex (comap (1 - K))` factors of `CarayolFiberCoincidencePkg.h_card`. -/
theorem carayol_quotient_fixedPts_card_linear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Λ : AddSubgroup V) (f : Module.End ℂ V) (hf : Λ ≤ Λ.comap f.toAddMonoidHom) :
    Nat.card {x : V ⧸ Λ // QuotientAddGroup.map Λ Λ f.toAddMonoidHom hf x = x} =
      Λ.relIndex (Λ.comap ((1 : Module.End ℂ V) - f).toAddMonoidHom) := by
  rw [carayol_quotient_fixedPts_card]
  congr 2

/-- Kuga–Sato power form: simultaneous fixed points of `(f i)ᵢ` on `(V ⧸ Λ)^ν` are counted by
`∏ i, Λ.relIndex (Λ.comap (id - f i))`. -/
theorem carayol_pi_quotient_fixedPts_card {V : Type*} [AddCommGroup V] {ν : ℕ}
    (Λ : AddSubgroup V) (f : Fin ν → V →+ V) (hf : ∀ i, Λ ≤ Λ.comap (f i)) :
    Nat.card {x : Fin ν → V ⧸ Λ // ∀ i, QuotientAddGroup.map Λ Λ (f i) (hf i) (x i) = x i} =
      ∏ i, Λ.relIndex (Λ.comap (AddMonoidHom.id V - f i)) := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin ν ↦ V ⧸ Λ)
    (p := fun i y ↦ QuotientAddGroup.map Λ Λ (f i) (hf i) y = y)), Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ carayol_quotient_fixedPts_card Λ (f i) (hf i)

end FixedPoints

section HeckeCoincidence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Coincidence points of the right-translation Hecke map `[(z, g)] ↦ [(z, g t)]` on
`CarayolSimilCurve`: `[(z, g)] = [(z, g t)]` iff some `γ ∈ G'(ℚ)₊` fixes `z` and `γ g k = g t`. -/
theorem carayol_similCurve_coincidence_iff {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (K' : Subgroup (carayolSimilAdelic D d)) (z : UpperHalfPlane) (g t : carayolSimilAdelic D d) :
    (Quotient.mk (carayolSimilCurveSetoid D τ₀ hsplit d K') (z, g) =
        Quotient.mk (carayolSimilCurveSetoid D τ₀ hsplit d K') (z, g * t)) ↔
      ∃ (γ : carayolSimilRatPos D d) (k : K'),
        carayolSimilActUHP τ₀ hsplit γ z = z ∧ carayolSimilDiagEmb γ * g * k.1 = g * t :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- **Elliptic classification of fixers**: `γ ∈ G'(ℚ)₊` fixing `z ∈ ℍ` is `e • ι(d₀)` with
`d₀ ∈ D⁺`, `toGL2Real d₀` fixes `z`, and `toGL2Real d₀` is central or elliptic with fixed point `z`. -/
theorem carayol_similActUHP_fixed_classify {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (γ : carayolSimilRatPos D d) {z : UpperHalfPlane}
    (hz : carayolSimilActUHP τ₀ hsplit γ z = z) :
    ∃ (d₀ : D.Carrierˣ) (e : (cmCompositum F d)ˣ), d₀ ∈ D.plusGroup τ₀ ∧
      γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val ∧
      0 < (D.toGL2Real τ₀ hsplit d₀).det.val ∧ D.toGL2Real τ₀ hsplit d₀ • z = z ∧
      (D.toGL2Real τ₀ hsplit d₀ ∈ Subgroup.center (GL (Fin 2) ℝ) ∨
        ∃ hell : (D.toGL2Real τ₀ hsplit d₀).IsElliptic,
          z = UpperHalfPlane.fixedPt (D.toGL2Real τ₀ hsplit d₀) hell) := by
  obtain ⟨d₀, e, hplus, hγ⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) γ.2
  have hfix : D.toGL2Real τ₀ hsplit d₀ • z = z := by
    rw [← carayolSimilActUHP_eq τ₀ hsplit γ hγ z]; exact hz
  have hdet : 0 < (D.toGL2Real τ₀ hsplit d₀).det.val := toGL2Real_det_pos_of_plus D τ₀ hsplit hplus
  have hdet' : 0 < (D.toGL2Real τ₀ hsplit d₀).val.det := by
    rwa [← Matrix.GeneralLinearGroup.val_det_apply]
  refine ⟨d₀, e, hplus, hγ, hdet, hfix, ?_⟩
  by_cases hc : D.toGL2Real τ₀ hsplit d₀ ∈ Subgroup.center (GL (Fin 2) ℝ)
  · exact Or.inl hc
  · have hell := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hdet' hc ⟨z, hfix⟩
    exact Or.inr ⟨hell, (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hdet' hell).mp hfix⟩

/-- Combined classification: every coincidence point `[(z, g)] = [(z, g t)]` comes from an
elliptic-or-central `d₀ ∈ D⁺` fixing `z`, with `ι(d₀)`-translate `γ = e • ι(d₀)` satisfying
`γ g k = g t`. -/
theorem carayol_similCurve_coincidence_classify {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (K' : Subgroup (carayolSimilAdelic D d)) (z : UpperHalfPlane) (g t : carayolSimilAdelic D d)
    (h : Quotient.mk (carayolSimilCurveSetoid D τ₀ hsplit d K') (z, g) =
        Quotient.mk (carayolSimilCurveSetoid D τ₀ hsplit d K') (z, g * t)) :
    ∃ (γ : carayolSimilRatPos D d) (k : K') (d₀ : D.Carrierˣ) (e : (cmCompositum F d)ˣ),
      carayolSimilDiagEmb γ * g * k.1 = g * t ∧ d₀ ∈ D.plusGroup τ₀ ∧
      γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val ∧
      0 < (D.toGL2Real τ₀ hsplit d₀).det.val ∧ D.toGL2Real τ₀ hsplit d₀ • z = z ∧
      (D.toGL2Real τ₀ hsplit d₀ ∈ Subgroup.center (GL (Fin 2) ℝ) ∨
        ∃ hell : (D.toGL2Real τ₀ hsplit d₀).IsElliptic,
          z = UpperHalfPlane.fixedPt (D.toGL2Real τ₀ hsplit d₀) hell) := by
  obtain ⟨γ, k, hz, hg⟩ := (carayol_similCurve_coincidence_iff hsplit K' z g t).mp h
  obtain ⟨d₀, e, hplus, hγ, hdet, hfix, hcl⟩ := carayol_similActUHP_fixed_classify hsplit γ hz
  exact ⟨γ, k, d₀, e, hg, hplus, hγ, hdet, hfix, hcl⟩

end HeckeCoincidence

end Lib.HilbertGalois.Carayol
