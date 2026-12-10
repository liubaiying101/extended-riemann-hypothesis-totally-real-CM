module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma isLocalHom_inertSigmaInt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    IsLocalHom (inertSigmaInt (F := F) hwσ) :=
  ⟨fun x hx ↦ by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hvy : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) *
        Valued.v y.1 = 1 := by
      have := congrArg (fun z : New.LocInt w ↦ Valued.v z.1) hy
      simpa [inertSigmaInt] using this
    have h1 : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) ≤ 1 := by
      rw [v_locSigma F hwσ]; exact x.2
    have hle : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) = 1 :=
      le_antisymm h1 (by
        by_contra hlt; push Not at hlt
        have hlt2 : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) *
            Valued.v y.1 < 1 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left y.2 zero_le) (by rwa [mul_one])
        exact hlt2.ne hvy)
    rw [v_locSigma F hwσ] at hle
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ by simp [h0] at hle
    exact ⟨⟨x.1⁻¹, by change Valued.v x.1⁻¹ ≤ 1; rw [map_inv₀, hle, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hx_ne)⟩⟩

noncomputable def inertResIncl {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    New.ResField (w.below F) →+* New.ResField w :=
  have _ := isLocalHom_inertInclInt hd h2 hσ hwσ hinert
  IsLocalRing.ResidueField.map (inertInclInt hd h2 hσ hwσ hinert)

noncomputable def inertResSigma {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    New.ResField w →+* New.ResField w :=
  have _ := isLocalHom_inertSigmaInt (F := F) hwσ
  IsLocalRing.ResidueField.map (inertSigmaInt (F := F) hwσ)

lemma inertResIncl_residueOrZero {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (x : New.LocInt (w.below F)) :
    inertResIncl hd h2 hσ hwσ hinert (New.residueOrZero x.1) =
      New.residueOrZero (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) := by
  have _ := isLocalHom_inertInclInt hd h2 hσ hwσ hinert
  let xw : New.LocInt w := inertInclInt hd h2 hσ hwσ hinert x
  rw [New.residueOrZero_coe x,
    show New.residueOrZero (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) =
      IsLocalRing.residue (New.LocInt w) xw from New.residueOrZero_coe xw]
  exact IsLocalRing.ResidueField.map_residue (inertInclInt hd h2 hσ hwσ hinert) x

lemma inertResSigma_residueOrZero {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocInt w) :
    inertResSigma (F := F) hwσ (New.residueOrZero x.1) =
      New.residueOrZero (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) := by
  have _ := isLocalHom_inertSigmaInt (F := F) hwσ
  let xw : New.LocInt w := inertSigmaInt (F := F) hwσ x
  rw [New.residueOrZero_coe x,
    show New.residueOrZero (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) =
      IsLocalRing.residue (New.LocInt w) xw from New.residueOrZero_coe xw]
  exact IsLocalRing.ResidueField.map_residue (inertSigmaInt (F := F) hwσ) x

lemma inertResSigma_comp_incl {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (r : New.ResField (w.below F)) :
    inertResSigma (F := F) hwσ (inertResIncl hd h2 hσ hwσ hinert r) =
      inertResIncl hd h2 hσ hwσ hinert r := by
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective r
  rw [← New.residueOrZero_coe x] at hx
  rw [← hx, inertResIncl_residueOrZero]
  have h1 : Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) ≤ 1 := by
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact x.2
  rw [inertResSigma_residueOrZero hwσ ⟨_, h1⟩, locSigma_comp_locIncl F hwσ]

lemma inertResSigma_sq {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (y : New.ResField w) :
    inertResSigma (F := F) hwσ (inertResSigma (F := F) hwσ y) = y := by
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective y
  rw [← New.residueOrZero_coe x] at hx
  rw [← hx, inertResSigma_residueOrZero hwσ x]
  have h1 : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) ≤ 1 := by
    rw [v_locSigma F hwσ]; exact x.2
  rw [inertResSigma_residueOrZero hwσ ⟨_, h1⟩, locSigma_involutive F hσ hwσ]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
