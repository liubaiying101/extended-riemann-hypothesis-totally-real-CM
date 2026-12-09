module

public import Lib.HilbertGalois.Carayol.CarayolTwistedReduction
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Morita `e₁₁ A[wE]` Grassmann weighted counts & twisted-reduction factoring

Proves the three geometric-combinatorial engines powering the degree-2 Carayol congruence relation
via the rank-`q²`, dim-`1` Morita direct summand `e₁₁ A[wE]`:
* `carayol_grassmann_weighted_count`: exact `Fin 2` Grassmann weighted-multiplicity identity
  `q ^ (2 - dim A) * |A ∩ (a₀ + W)| = q ^ (2 - dim (A ⊔ W)) * |(A ⊔ W) ∩ (a₀ + W)|`
  for every subspaces `A, W ≤ (ResField wE)²` and every `a₀`,
* `carayol_morita_exists_nonzero_reduction_kernel`: whenever reduction `red : (Fin 2 → ResField wE) →+ T`
  has `Nat.card T < wE.q ^ 2`, its kernel `W := ker red` is nonzero (`W ≠ ⊥`),
* `carayolTwistedReduction_exists_comp_eq_smul`: matching weighted section counts `l^f * m = l^{f'} * m'`
  with a local-equation parameter `θ` implies `υ • g'` factors through `g` (`∃ ν, g ≫ ν = υ • g'`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Submodule MonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section MoritaKernelDefs

/-- Number of sections in a family `c : ι → M` whose reduction under `red` equals `a₀`. -/
def carayolSectionCount {ι M T : Type} (red : M → T) (c : ι → M) (a₀ : T) : ℕ :=
  Nat.card {i : ι // red (c i) = a₀}

/-- Local equation `r : B` for a family of sections `c : ι → S` at a local `k`-algebra point
`a : (Over.map (specMap π)).obj (specOver k B) ⟶ A` over `V`: vanishing of `a ≫ ψ` along `frobPow`
forces `r ^ (l^f) = 0` when `υ` maps `ker ψ` into `range c`, and conversely `r ^ (l^{f'}) = 0` forces
`a ≫ ψ'` to vanish along `frobPow` when `ψ'` kills `c`. -/
structure CarayolIsLocalEquation {V k B : Type} [CommRing V] [Field k] [CommRing B] [Algebra k B]
    {π : V →+* k} {A : Over (Spec (CommRingCat.of V))} [New.AddObj A]
    {M : Type} (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ A))
    {ι : Type} (c : ι → M)
    (a : (Over.map (New.specMap π)).obj (New.specOver k B) ⟶ A) (r : B) : Prop where
  pow_eq_zero_of_comp_eq_zero :
    ∀ {l f : ℕ} [Fact l.Prime] [CharP k l] {A' : Over (Spec (CommRingCat.of V))} [New.AddObj A']
      (ψ : A ⟶ A') [New.IsAdditive ψ] {υ : M → M},
      (∀ m : M, torsionPt m ≫ ψ = 0 → υ m ∈ Set.range c) →
      (a₀ : (Over.map (New.specMap π)).obj (New.specOver k B) ⟶ A) →
      (carayolFrobeniusTwist π l f).app (New.specOver k B) ≫ a₀ ≫ ψ = 0 →
      a = a₀ → r ^ (l ^ f) = 0
  frob_comp_eq_zero_of_pow_eq_zero :
    ∀ {l f' : ℕ} [Fact l.Prime] [CharP k l] {A' : Over (Spec (CommRingCat.of V))} [New.AddObj A']
      (ψ' : A ⟶ A') [New.IsAdditive ψ'],
      (∀ i : ι, torsionPt (c i) ≫ ψ' = 0) →
      r ^ (l ^ f') = 0 →
      (carayolFrobeniusTwist π l f').app (New.specOver k B) ≫ a ≫ ψ' = 0

end MoritaKernelDefs

section MoritaKernelTheorems

/-- **Exact `Fin 2` Grassmann weighted-multiplicity identity**: for any finite place `wE`, any two
subspaces `A, W ≤ (ResField wE)²`, and any coset representative `a₀ : Fin 2 → ResField wE`,
`wE.q ^ (2 - dim A) * |{x ∈ A | x - a₀ ∈ W}| = wE.q ^ (2 - dim (A ⊔ W)) * |{x ∈ A ⊔ W | x - a₀ ∈ W}|`. -/
theorem carayol_grassmann_weighted_count {E : Type} [Field E] [NumberField E]
    (wE : New.FinPlace E) (A W : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
    (a₀ : Fin 2 → New.ResField wE) :
    wE.q ^ (2 - Module.finrank (New.ResField wE) A) *
        Nat.card {x : Fin 2 → New.ResField wE // x ∈ A ∧ x - a₀ ∈ W} =
      wE.q ^ (2 - Module.finrank (New.ResField wE) ↥(A ⊔ W)) *
        Nat.card {x : Fin 2 → New.ResField wE // x ∈ A ⊔ W ∧ x - a₀ ∈ W} := by
  by_cases ha₀ : a₀ ∈ A ⊔ W
  · obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp ha₀
    let e₁ : {x : Fin 2 → New.ResField wE // x ∈ A ∧ x - (a + w) ∈ W} ≃ ↥(A ⊓ W) :=
      { toFun := fun x ↦ ⟨x.1 - a, Submodule.mem_inf.mpr
          ⟨sub_mem x.2.1 ha, by
            simpa [sub_add_eq_sub_sub, sub_add_cancel] using add_mem x.2.2 hw⟩⟩
        invFun := fun y ↦ ⟨y.1 + a, add_mem (Submodule.mem_inf.mp y.2).1 ha, by
          rw [show y.1 + a - (a + w) = y.1 - w by abel]
          exact sub_mem (Submodule.mem_inf.mp y.2).2 hw⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 a)
        right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 a) }
    let e₂ : {x : Fin 2 → New.ResField wE // x ∈ A ⊔ W ∧ x - (a + w) ∈ W} ≃ ↥W :=
      { toFun := fun x ↦ ⟨x.1 - (a + w), x.2.2⟩
        invFun := fun y ↦ ⟨y.1 + (a + w), add_mem (Submodule.mem_sup_right y.2)
          (add_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hw)), by simp⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 (a + w))
        right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 (a + w)) }
    have hA_le : Module.finrank (New.ResField wE) A ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
    have hAW_le : Module.finrank (New.ResField wE) ↥(A ⊔ W) ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (A ⊔ W)
    have h_dim := Submodule.finrank_sup_add_finrank_inf_eq A W
    rw [Nat.card_congr e₁, Nat.card_congr e₂,
      Module.natCard_eq_pow_finrank (K := New.ResField wE) (V := ↥(A ⊓ W)),
      Module.natCard_eq_pow_finrank (K := New.ResField wE) (V := ↥W),
      New.card_ResField, ← pow_add, ← pow_add]
    congr 1
    omega
  · have : IsEmpty {x : Fin 2 → New.ResField wE // x ∈ A ⊔ W ∧ x - a₀ ∈ W} :=
      ⟨fun x ↦ ha₀ (by simpa using sub_mem x.2.1 (Submodule.mem_sup_right x.2.2))⟩
    have : IsEmpty {x : Fin 2 → New.ResField wE // x ∈ A ∧ x - a₀ ∈ W} :=
      ⟨fun x ↦ ha₀ (by
        simpa using sub_mem (Submodule.mem_sup_left x.2.1) (Submodule.mem_sup_right x.2.2))⟩
    simp

/-- Whenever an `𝓞 E`-linear reduction map `red : (Fin 2 → ResField wE) →ₗ[ResField wE] T`
(or additive reduction into a finite target `T` with `Nat.card T < wE.q ^ 2`) fails to be
injective, its kernel `W` is a nonzero subspace of `(ResField wE)²`. -/
theorem carayol_morita_exists_nonzero_reduction_kernel {E : Type} [Field E] [NumberField E]
    (wE : New.FinPlace E) {T : Type} [AddCommGroup T] [Module (New.ResField wE) T] [Finite T]
    (red : (Fin 2 → New.ResField wE) →ₗ[New.ResField wE] T)
    (hcard : Nat.card T < wE.q ^ 2) :
    LinearMap.ker red ≠ ⊥ := by
  intro hker
  have hinj : Function.Injective red := LinearMap.ker_eq_bot.mp hker
  have hle : Nat.card (Fin 2 → New.ResField wE) ≤ Nat.card T :=
    Nat.card_le_card_of_injective red hinj
  rw [Nat.card_fun, Nat.card_fin, New.card_ResField] at hle
  omega

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
  {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
  {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

/-- **Twisted-reduction factoring from matching weighted section counts**: given twisted reductions
`g, g'` (weights `l^f`, `l^{f'}`) of `ψ, ψ'`, if at every local Noetherian `k`-algebra point
`u ∈ ker g` there is a parameter `θ` giving local equations `θ ^ m` for `c` and `θ ^ m'` for `c'`
with `l^f * m = l^{f'} * m'`, then `υ • g'` factors through `g` (`∃ ν, g ≫ ν = υ • g'`). -/
theorem carayolTwistedReduction_exists_comp_eq_smul {V k : Type} [CommRing V] [Field k]
    [IsAlgClosed k] {π : V →+* k} {l f f' : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {hx₀ : New.specMap π ≫ y = x₀}
    {hx₁ : New.specMap ((iterateFrobenius k l f).comp π) ≫ y₁ = x₁}
    {hx₂ : New.specMap ((iterateFrobenius k l f').comp π) ≫ y₂ = x₂}
    {qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀)}
    {qx₁ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k l f).comp π)) (y₁.pullbackMap hx₁)}
    {qx₂ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k l f').comp π)) (y₂.pullbackMap hx₂)}
    {ψ : y.groupScheme ⟶ y₁.groupScheme} {ψ' : y.groupScheme ⟶ y₂.groupScheme}
    {g : x₀.groupScheme ⟶ x₁.groupScheme} {g' : x₀.groupScheme ⟶ x₂.groupScheme}
    [New.IsAdditive ψ] [New.IsAdditive ψ'] [New.IsIsogeny g]
    (hg : CarayolTwistedReduction qx₀ qx₁ ψ g)
    (hg' : CarayolTwistedReduction qx₀ qx₂ ψ' g')
    {M ι ι' : Type} (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme))
    (c : ι → M) (c' : ι' → M) {υ : 𝓞 (cmCompositum F d)} {υM : M → M}
    (h_into : ∀ m : M, torsionPt m ≫ ψ = 0 → υM m ∈ Set.range c)
    (h_kills : ∀ i : ι', torsionPt (c' i) ≫ ψ' = 0)
    (h_local : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : New.specOver k B ⟶ x₀.groupScheme), u ≫ g = 0 →
      ∃ (θ : B) (m m' : ℕ),
        l ^ f * m = l ^ f' * m' ∧
        CarayolIsLocalEquation torsionPt c (qx₀.pointEquiv u) (θ ^ m) ∧
        CarayolIsLocalEquation torsionPt c' (υ • qx₀.pointEquiv u) (θ ^ m')) :
    ∃ ν : x₁.groupScheme ⟶ x₂.groupScheme, New.IsAdditive ν ∧ g ≫ ν = υ • g' := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hg'_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) g' := hg'.isLinear
  refine New.Variety.exists_isAdditive_comp_eq_of_isIsogeny g (υ • g') ?_
  intro B _ _ _ _ _ u hu
  obtain ⟨θ, m, m', h_mul, h_eq, h_eq'⟩ := h_local B u hu
  have h_frob_zero :
      (carayolFrobeniusTwist π l f).app (New.specOver k B) ≫ qx₀.pointEquiv u ≫ ψ = 0 := by
    simp [← hg.pointEquiv_comp, hu]
  have h_pow : (θ ^ m) ^ l ^ f = 0 :=
    h_eq.pow_eq_zero_of_comp_eq_zero ψ h_into (qx₀.pointEquiv u) h_frob_zero rfl
  have h_pow' : (θ ^ m') ^ l ^ f' = 0 := by
    rwa [← pow_mul, mul_comm m, h_mul, mul_comm, pow_mul] at h_pow
  have h_frob :
      (carayolFrobeniusTwist π l f').app (New.specOver k B) ≫ (υ • qx₀.pointEquiv u) ≫ ψ' = 0 :=
    h_eq'.frob_comp_eq_zero_of_pow_eq_zero ψ' h_kills h_pow'
  refine qx₂.pointEquiv.map_eq_zero_iff.mp ?_
  rw [New.ModuleObj.comp_smul, ← hg'_lin.smul_comp, hg'.pointEquiv_comp, map_smul, h_frob]

end MoritaKernelTheorems

end Lib.HilbertGalois.Carayol
