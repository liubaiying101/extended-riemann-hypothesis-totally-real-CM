module

public import Lib.HilbertGalois.Carayol.CarayolDualLagrangian
import Mathlib.Tactic.Lemma

/-!
# Base definitions for Carayol Riemann theta relations (`carayolRescaledBeta` & `carayolThetaProduct`)

Defines:
* `carayolRescaledBeta B β = |T| • β - ⌊|T| / 2⌋` and `carayolRescaledAction`,
* `carayolRTorsionLattice L r = {x : V | r • x ∈ L}`,
* `carayol_map_mem_dualLattice` and `carayolDualTorsionSmul` (`R`-action on `CarayolDualTorsion B`),
* `carayolThetaProduct` (`z ↦ ∏_k θ_{μ k}(F (p k).1 z + F (p k).2 w)`).
-/

@[expose] public section

noncomputable section

open Complex Submodule QuotientAddGroup
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section CarayolRiemannDefs

variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  [Module.Finite ℤ R] {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L}
  {F : R →+* V →L[ℂ] V} {β : R}

/-- Rescaled CM element `β₁ = |T| • β - ⌊|T| / 2⌋` (matching `New.PEL.rescaledBeta`), so that
`star β₁ = 1 - β₁` when `Odd |T|` and `F β₁` stabilizes every sublattice between `L` and `B∨`. -/
def carayolRescaledBeta (B : New.ThetaTori.LatticeForm L) (β : R) : R :=
  Nat.card (CarayolDualTorsion B) • β - ((Nat.card (CarayolDualTorsion B) / 2 : ℕ) : R)

omit [IsDomain R] [Module.Finite ℤ R] in
/-- Rescaled `New.ThetaTori.IsHermitianAction` for `carayolRescaledBeta B β` when `Odd |T|`. -/
theorem carayolRescaledAction (h : New.ThetaTori.IsHermitianAction L B F β)
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) :
    New.ThetaTori.IsHermitianAction L B F (carayolRescaledBeta B β) where
  map_mem := h.map_mem
  conj_symm := h.conj_symm
  pos := h.pos
  adjoint := h.adjoint
  riemannForm_integral := h.riemannForm_integral
  star_eq_one_sub := by
    obtain ⟨k, hk⟩ := hodd
    have hdiv : Nat.card (CarayolDualTorsion B) / 2 = k := by omega
    rw [carayolRescaledBeta, hdiv, hk, nsmul_eq_mul, star_sub, star_mul, star_natCast,
      star_natCast, h.star_eq_one_sub]
    push_cast
    ring

/-- The `r`-torsion preimage lattice `{x : V | r • x ∈ L}` inside `V`. -/
def carayolRTorsionLattice (L : Submodule ℤ V) (r : ℕ) : Submodule ℤ V where
  carrier := {x : V | r • x ∈ L}
  add_mem' hx hy := by simpa [smul_add] using L.add_mem hx hy
  zero_mem' := by simp
  smul_mem' n x hx := by simpa [smul_comm r n x] using L.smul_mem n hx

omit [IsDomain R] [Module.Finite ℤ R] in
/-- `F a` maps `B.dualLattice` into itself whenever `h : IsHermitianAction L B F β`. -/
lemma carayol_map_mem_dualLattice (h : New.ThetaTori.IsHermitianAction L B F β) (a : R)
    {x : V} (hx : x ∈ B.dualLattice) : F a x ∈ B.dualLattice := by
  intro l hl
  have hadj : B.riemannForm (F a x) l = B.riemannForm x (F (star a) l) := by
    simp only [New.riemannForm_def, h.adjoint a x l]
    have h2 := h.adjoint (star a) l x
    rw [star_star] at h2
    rw [← h2]
  rw [hadj]
  exact hx _ (h.map_mem (star a) l hl)

/-- Natural `R`-action on `CarayolDualTorsion B = B.dualLattice ⧸ L` induced by `F`. -/
def carayolDualTorsionSmul (h : New.ThetaTori.IsHermitianAction L B F β)
    (a : R) (t : CarayolDualTorsion B) : CarayolDualTorsion B :=
  QuotientAddGroup.lift (L.submoduleOf B.dualLattice).toAddSubgroup
    ({ toFun := fun x ↦ QuotientAddGroup.mk ⟨F a x.1, carayol_map_mem_dualLattice h a x.2⟩
       map_zero' := by
         change QuotientAddGroup.mk _ = (0 : CarayolDualTorsion B)
         rw [QuotientAddGroup.eq_zero_iff]
         show (F a (0 : V)) ∈ L
         simp
       map_add' := fun x y ↦ by simp [map_add]; rfl })
    (fun x hx ↦ by
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk _ = (0 : CarayolDualTorsion B)
      rw [QuotientAddGroup.eq_zero_iff]
      exact h.map_mem a x.1 hx) t

/-- Degree-`|K|` Riemann theta product `z ↦ ∏_k θ_{μ k}(F (p k).1 z + F (p k).2 w)`. -/
def carayolThetaProduct (h : New.ThetaTori.IsHermitianAction L B F β) (θ₀ : V → ℂ)
    {K : Type} [Fintype K] (p : K → R × R) (μ : K → CarayolDualTorsion B) (w z : V) : ℂ :=
  ∏ k : K, carayolThetaCoord h θ₀ (μ k) (F (p k).1 z + F (p k).2 w)

end CarayolRiemannDefs

end Lib.HilbertGalois.Carayol
