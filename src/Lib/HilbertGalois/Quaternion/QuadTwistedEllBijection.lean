module

public import Lib.HilbertGalois.Quaternion.QuadTwistedEllBookDecomp
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Orbit bijection between twisted `Γ_c`-orbits and `QuadPTGroup`-orbits on `SignVec F × (G/K)`

Twisted analogue of the second half of `GL2EllipticBijection`:
* `QuadEllTarget`: sigma type of `(c, Γ_c-orbit in twisted conjugacy class c')`.
* `quadEllMkOrb`, `quadEllMkOrb_eq`, `quadEllOrbΦ₀`, `quadEllOrbΦ₀_inv`.
* `quadEllOrbEquiv`: `QuadPTGroup`-equivariant bijection between
  `QuadPTGroup \ (SignVec F × (GL₂(𝔸f_{F₀}) / K₁(𝔫₀)))` and `QuadEllTarget`.
* `quadEllDoubleCosetEquiv`: identification of `QuadPTGroup`-orbits on `GL₂(𝔸f_{F₀}) / K₁(𝔫₀)`
  with `Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁)`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma scalar_comm_qeb {K : Type*} [Field K] (a : Kˣ) (M : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * M =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

/-- Target sigma type of `(c, projGamma-orbit in twisted conjugacy class c')`. -/
abbrev QuadEllTarget (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c' : Quotient (quadTwistedConjSetoid F d 𝔫)) : Type :=
  Σ c : NarrowClassGroup (quadExtField F d),
    {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫) //
      Quotient.mk (quadTwistedConjSetoid F d 𝔫) (QuadTwistedQuot.out F o.out).1 = c'}

omit [NumberField.IsTotallyReal (quadExtField F d)] in
lemma quadEllTarget_snd_eq {P₀ : PolarizationData (quadExtField F d)} {𝔫 : (Ideal (𝓞 F))⁰}
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)} {a b : QuadEllTarget F P₀ 𝔫 c'}
    (hab : a = b) (h : a.1 = b.1) : h ▸ a.2.1 = b.2.1 := by
  subst hab; rfl

def quadEllMkOrb
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {γ₁ : GL (Fin 2) (quadExtField F d)}
    (hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c')
    (c : NarrowClassGroup (quadExtField F d)) (s : GL (Fin 2) (quadExtField F d))
    (hs : s⁻¹ * γ₁ * quadSigmaGL2 F d s ∈ GL2Plus (quadExtField F d)) :
    QuadEllTarget F P₀ 𝔫 c' :=
  let γ₂ : GL2Plus (quadExtField F d) := ⟨s⁻¹ * γ₁ * quadSigmaGL2 F d s, hs⟩
  let o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫) :=
    Quotient.mk (MulAction.orbitRel (projGamma P₀ (quadExtLevel F d 𝔫) c) (QuadTwistedQuot F d 𝔫))
      (QuadTwistedQuot.mk F 𝔫 γ₂)
  ⟨c, ⟨o, by
    obtain ⟨δ, a, ha, ho_eq⟩ := quadOrbit_out_rep F P₀ 𝔫 c γ₂ o rfl
    have hrel : (quadTwistedConjSetoid F d 𝔫).r γ₁ (QuadTwistedQuot.out F o.out).1 :=
      ⟨quadSigmaGL2 F d δ.1 * s⁻¹, ⟨a, ha⟩, by
        rw [ho_eq]
        simp only [γ₂, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
        group⟩
    exact (Quotient.sound ((quadTwistedConjSetoid F d 𝔫).symm hrel)).trans hγ₁_cls⟩⟩

omit [NumberField.IsTotallyReal (quadExtField F d)] in
lemma quadEllMkOrb_eq
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {γ₁ : GL (Fin 2) (quadExtField F d)}
    (hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c')
    (c : NarrowClassGroup (quadExtField F d)) (s₁ s₂ : GL (Fin 2) (quadExtField F d))
    (hs₁ : s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁ ∈ GL2Plus (quadExtField F d))
    (hs₂ : s₂⁻¹ * γ₁ * quadSigmaGL2 F d s₂ ∈ GL2Plus (quadExtField F d))
    (hδ : quadSigmaGL2 F d (s₁⁻¹ * s₂) ∈ Gamma P₀ (quadExtLevel F d 𝔫) c) :
    quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c s₁ hs₁ = quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c s₂ hs₂ := by
  dsimp only [quadEllMkOrb]; congr 1; apply Subtype.ext; apply Quotient.sound
  refine ⟨QuotientGroup.mk ⟨quadSigmaGL2 F d (s₁⁻¹ * s₂), hδ⟩, ?_⟩
  dsimp only; rw [quadTwisted_mk_smul]; congr 1; apply Subtype.ext
  change quadSigmaGL2 F d (quadSigmaGL2 F d (s₁⁻¹ * s₂)) *
      (s₂⁻¹ * γ₁ * quadSigmaGL2 F d s₂) * (quadSigmaGL2 F d (s₁⁻¹ * s₂))⁻¹ =
    s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁
  rw [quadSigmaGL2_involutive F hσ, map_mul, map_inv]; group

def quadEllOrbΦ₀
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {γ₁ : GL (Fin 2) (quadExtField F d)}
    (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d))
    (hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c')
    (p : SignVec F × (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫))) :
    QuadEllTarget F P₀ 𝔫 c' :=
  quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls (quadDecompOf F hσ P₀ 𝔫 p).1 (quadDecompOf F hσ P₀ 𝔫 p).2.1
    (twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ (quadDecompOf_spec F hσ P₀ 𝔫 p).1)

omit [NumberField.IsTotallyReal (quadExtField F d)] in
def quadEllDoubleCosetEquiv (𝔫 : (Ideal (𝓞 F))⁰) (γ₁ : GL (Fin 2) (quadExtField F d)) :
    MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁)
        (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)) ≃
      Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) :=
  Equiv.ofBijective (Quotient.lift
      (fun q : GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫) ↦
        Quotient.mk (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) q.out)
      fun q₁ q₂ ⟨t, ht⟩ ↦ by
        obtain ⟨t, rfl⟩ : ∃ t', QuadPTGroup.mk F t' = t := ⟨_, QuadPTGroup.mk_out F t⟩
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 (quadExtLevel F d 𝔫))
          (diagEmb t.1 * q₂.out)
        have hq : q₁ = QuotientGroup.mk (diagEmb t.1 * q₂.out) := by
          rw [← ht]; conv_lhs => rw [← QuotientGroup.out_eq' q₂]
          rfl
        have hres : Quotient.mk (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) q₂.out =
            Quotient.mk (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) q₁.out :=
          Quotient.sound ⟨t, k₀, by rw [hq, hk₀]⟩
        exact hres.symm)
    ⟨fun o₁ o₂ h ↦ Quotient.inductionOn₂ o₁ o₂ (fun q₁ q₂ h ↦ by
        obtain ⟨t, u, hu⟩ := Quotient.exact h
        exact Quotient.sound ⟨QuadPTGroup.mk F
          ⟨t.1⁻¹, (quadTwistedProjCentralizer F d 𝔫 γ₁).inv_mem t.2⟩, by
          conv_lhs => rw [← QuotientGroup.out_eq' q₂]
          rw [← QuotientGroup.out_eq' q₁]
          change QuotientGroup.mk (diagEmb t.1⁻¹ * q₂.out) = QuotientGroup.mk q₁.out
          exact QuotientGroup.eq.mpr (by
            rw [hu, show (diagEmb t.1⁻¹ * (diagEmb t.1 * q₁.out * u.1))⁻¹ * q₁.out = u.1⁻¹ by
              simp only [map_inv]; group]
            exact (K1 (quadExtLevel F d 𝔫)).inv_mem u.2)⟩) h,
      fun q_dc ↦ Quotient.inductionOn q_dc fun g ↦
        ⟨Quotient.mk _ (QuotientGroup.mk g), Quotient.sound (by
          obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 (quadExtLevel F d 𝔫)) g
          exact ⟨1, k₀⁻¹, by simp [hk₀]⟩)⟩⟩

variable [NumberField.IsTotallyReal F]

lemma quadEllOrbΦ₀_inv
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {γ₁ : GL (Fin 2) (quadExtField F d)}
    (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d))
    (hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c')
    (t : QuadPTGroup F d 𝔫 γ₁)
    (p : SignVec F × (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫))) :
    quadEllOrbΦ₀ F hσ P₀ 𝔫 hγ₁ hγ₁_cls (t • p) = quadEllOrbΦ₀ F hσ P₀ 𝔫 hγ₁ hγ₁_cls p := by
  rcases p with ⟨ε, q⟩
  obtain ⟨t, rfl⟩ : ∃ t', QuadPTGroup.mk F t' = t := ⟨_, QuadPTGroup.mk_out F t⟩
  have h1 := quadDecompOf_spec F hσ P₀ 𝔫 (ε, q)
  have h2' := quadDecompOf_spec F hσ P₀ 𝔫 (QuadPTGroup.mk F t • (ε, q))
  rcases hd1 : quadDecompOf F hσ P₀ 𝔫 (ε, q) with ⟨c₁, s₁, u₁⟩
  rcases hd2 : quadDecompOf F hσ P₀ 𝔫 (QuadPTGroup.mk F t • (ε, q)) with ⟨c₂, s₂, u₂⟩
  rw [hd1] at h1; rw [hd2] at h2'; dsimp only at h1 h2'
  obtain ⟨hs₁, hq₁⟩ := h1; obtain ⟨hs₂, hq₂⟩ := h2'
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 (quadExtLevel F d 𝔫)) (diagEmb t.1 * q.out)
  have hqt_out : (QuadPTGroup.mk F t • q).out =
      diagEmb (t.1 * s₁) * quadSigmaGL2Adele F d (componentRep P₀ c₁) * (u₁ * k₀).1 := by
    have hmk : QuadPTGroup.mk F t • q = QuotientGroup.mk (diagEmb t.1 * q.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    change _ = diagEmb (t.1 * s₁) * quadSigmaGL2Adele F d (componentRep P₀ c₁) * (u₁.1 * k₀.1)
    rw [hmk, hk₀, ← hq₁, map_mul]; group
  have hs_eq : detSign (t.1 * s₁) = detSign s₂ := by
    have hsm : (QuadPTGroup.mk F t • (ε, q)).1 = detSignF F d t.1 * ε := rfl
    rw [map_mul, ← liftSign_detSignF_eq_of_sigma_inv F h2 hσ
      (detSign_sigma_inv_of_projCentralizer F 𝔫 t.2), hs₁, ← map_mul, hs₂, hsm]
  obtain ⟨hc, hδ⟩ := quadDecomp_unique F hσ P₀ 𝔫 hs_eq (hqt_out.symm.trans hq₂.symm)
  have hts₁_pos : (t.1 * s₁)⁻¹ * γ₁ * quadSigmaGL2 F d (t.1 * s₁) ∈
      GL2Plus (quadExtField F d) :=
    twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ (hs_eq.trans hs₂)
  have hs₁_pos : s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁ ∈ GL2Plus (quadExtField F d) :=
    twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs₁
  have hs₂_pos : s₂⁻¹ * γ₁ * quadSigmaGL2 F d s₂ ∈ GL2Plus (quadExtField F d) :=
    twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs₂
  dsimp only [quadEllOrbΦ₀]; simp only [hd1, hd2]
  subst hc
  refine Eq.trans (quadEllMkOrb_eq F hσ P₀ 𝔫 hγ₁_cls c₁ (t.1 * s₁) s₂ hts₁_pos hs₂_pos hδ).symm ?_
  dsimp only [quadEllMkOrb]; congr 1; apply Subtype.ext
  obtain ⟨⟨α, hα⟩, haK⟩ := (quadTwistedProjCentralizer F d 𝔫 γ₁).inv_mem t.2
  have hconj : (t.1 * s₁)⁻¹ * γ₁ * quadSigmaGL2 F d (t.1 * s₁) =
      (s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁) * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have h1' : t.1⁻¹ * γ₁ * (quadSigmaGL2 F d t.1⁻¹)⁻¹ * γ₁⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    rw [map_inv, inv_inv] at h1'
    have htγ : t.1⁻¹ * γ₁ * quadSigmaGL2 F d t.1 =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁ := by rw [← h1']; group
    calc (t.1 * s₁)⁻¹ * γ₁ * quadSigmaGL2 F d (t.1 * s₁)
        = s₁⁻¹ * (t.1⁻¹ * γ₁ * quadSigmaGL2 F d t.1) * quadSigmaGL2 F d s₁ := by
          rw [map_mul]; group
      _ = s₁⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁) * quadSigmaGL2 F d s₁ := by
          rw [htγ]
      _ = s₁⁻¹ * (γ₁ * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * quadSigmaGL2 F d s₁ := by
          rw [scalar_comm_qeb]
      _ = s₁⁻¹ * γ₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * quadSigmaGL2 F d s₁) := by
          group
      _ = (s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁) * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
          rw [scalar_comm_qeb]; group
  apply Quotient.sound; refine ⟨1, ?_⟩; dsimp only; rw [one_smul]
  apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]
  change (s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁)⁻¹ *
      ((t.1 * s₁)⁻¹ * γ₁ * quadSigmaGL2 F d (t.1 * s₁)) ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)
  rw [hconj, inv_mul_cancel_left]; exact ⟨⟨α, rfl⟩, hα ▸ haK⟩

def quadEllOrbEquiv
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {γ₁ : GL (Fin 2) (quadExtField F d)}
    (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d))
    (hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c') :
    MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁)
        (SignVec F × (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫))) ≃
      QuadEllTarget F P₀ 𝔫 c' :=
  Equiv.ofBijective
    (Quotient.lift (quadEllOrbΦ₀ F hσ P₀ 𝔫 hγ₁ hγ₁_cls) fun _ b ⟨t, ht⟩ ↦
      ht ▸ quadEllOrbΦ₀_inv F h2 hσ P₀ 𝔫 hγ₁ hγ₁_cls t b)
    (by
      let PT := QuadPTGroup F d 𝔫 γ₁
      refine ⟨fun o₁ o₂ h ↦ ?_, fun ⟨c, ⟨o, ho⟩⟩ ↦ ?_⟩
      · induction o₁ using Quotient.inductionOn with
        | h p₁ => induction o₂ using Quotient.inductionOn with
          | h p₂ =>
            have h1 := quadDecompOf_spec F hσ P₀ 𝔫 p₁
            have h2' := quadDecompOf_spec F hσ P₀ 𝔫 p₂
            rcases hd1 : quadDecompOf F hσ P₀ 𝔫 p₁ with ⟨c₁, s₁, u₁⟩
            rcases hd2 : quadDecompOf F hσ P₀ 𝔫 p₂ with ⟨c₂, s₂, u₂⟩
            rw [hd1] at h1; rw [hd2] at h2'; dsimp only at h1 h2'
            obtain ⟨hs₁, hq₁⟩ := h1; obtain ⟨hs₂, hq₂⟩ := h2'
            have hs₁_pos := twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs₁
            have hs₂_pos := twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs₂
            have h' : quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c₁ s₁ hs₁_pos =
                quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c₂ s₂ hs₂_pos := by
              simpa [quadEllOrbΦ₀, hd1, hd2] using h
            have hc : c₁ = c₂ := congrArg Sigma.fst h'
            have horb : hc ▸ (quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c₁ s₁ hs₁_pos).2.1 =
                (quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c₂ s₂ hs₂_pos).2.1 :=
              quadEllTarget_snd_eq F h' hc
            subst hc
            dsimp only [quadEllMkOrb] at horb
            obtain ⟨qδ, hqδ⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact horb.symm)
            induction qδ using QuotientGroup.induction_on with
            | H δ =>
              rw [quadTwisted_mk_smul] at hqδ
              have hcent : (quadSigmaGL2 F d δ.1 * (s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁) * δ.1⁻¹)⁻¹ *
                  (s₂⁻¹ * γ₁ * quadSigmaGL2 F d s₂) ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
                Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hqδ)
              let t₀ : GL (Fin 2) (quadExtField F d) := s₂ * quadSigmaGL2 F d δ.1 * s₁⁻¹
              have ht₀ : t₀ ∈ quadTwistedProjCentralizer F d 𝔫 γ₁ := by
                set A := quadSigmaGL2 F d δ.1 * (s₁⁻¹ * γ₁ * quadSigmaGL2 F d s₁) * δ.1⁻¹
                set B := s₂⁻¹ * γ₁ * quadSigmaGL2 F d s₂
                have hAB : A * B⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := by
                  rw [show A * B⁻¹ = A * (A⁻¹ * B)⁻¹ * A⁻¹ by group]
                  exact (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _
                    ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).inv_mem hcent) A
                change t₀ * γ₁ * (quadSigmaGL2 F d t₀)⁻¹ * γ₁⁻¹ ∈
                  gl2CenterUnitsIn (quadExtLevel F d 𝔫)
                rw [show t₀ * γ₁ * (quadSigmaGL2 F d t₀)⁻¹ * γ₁⁻¹ = s₂ * (A * B⁻¹) * s₂⁻¹ by
                  simp only [t₀, A, B, map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group]
                exact (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ hAB s₂
              apply Quotient.sound
              refine ⟨QuadPTGroup.mk F
                ⟨t₀⁻¹, (quadTwistedProjCentralizer F d 𝔫 γ₁).inv_mem ht₀⟩, Prod.ext ?_ ?_⟩
              · change detSignF F d t₀⁻¹ * p₂.1 = p₁.1
                have hds1 : detSignF F d s₁ = p₁.1 := funext fun τ ↦ by
                  change detSign s₁ (quadPlaceSection F d τ) = p₁.1 τ
                  rw [hs₁, liftSign_section]
                have hds2 : detSignF F d s₂ = p₂.1 := funext fun τ ↦ by
                  change detSign s₂ (quadPlaceSection F d τ) = p₂.1 τ
                  rw [hs₂, liftSign_section]
                have hdδ : detSignF F d (quadSigmaGL2 F d δ.1) = 1 := funext fun τ ↦ by
                  change detSign (quadSigmaGL2 F d δ.1) (quadPlaceSection F d τ) = 1
                  rw [detSign_eq_one_iff.mpr (quadSigmaGL2_mem_GL2Plus F δ.2.1)]; rfl
                rw [map_inv, show detSignF F d t₀ = detSignF F d s₂ * (detSignF F d s₁)⁻¹ by
                  dsimp only [t₀]; rw [map_mul, map_mul, map_inv, hdδ, mul_one], hds1, hds2]
                group
              · change QuadPTGroup.mk F ⟨t₀⁻¹, (quadTwistedProjCentralizer F d 𝔫 γ₁).inv_mem ht₀⟩ •
                  p₂.2 = p₁.2
                rw [← QuotientGroup.out_eq' p₂.2, ← QuotientGroup.out_eq' p₁.2]
                change QuotientGroup.mk (diagEmb t₀⁻¹ * p₂.2.out) = QuotientGroup.mk p₁.2.out
                apply QuotientGroup.eq.mpr; obtain ⟨v, hv, hv_eq⟩ := δ.2.2
                have hv_eq' : componentRep P₀ c₁ * v * (componentRep P₀ c₁)⁻¹ = diagEmb δ.1 := hv_eq
                have hσv_eq := congrArg (quadSigmaGL2Adele F d) hv_eq'
                simp only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb] at hσv_eq
                rw [← hq₁, ← hq₂,
                  show diagEmb t₀⁻¹ = diagEmb s₁ * (diagEmb (quadSigmaGL2 F d δ.1))⁻¹ *
                    (diagEmb s₂)⁻¹ by simp only [t₀, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc],
                  ← hσv_eq, show (diagEmb s₁ * (quadSigmaGL2Adele F d (componentRep P₀ c₁) *
                    quadSigmaGL2Adele F d v * (quadSigmaGL2Adele F d (componentRep P₀ c₁))⁻¹)⁻¹ *
                    (diagEmb s₂)⁻¹ * (diagEmb s₂ * quadSigmaGL2Adele F d (componentRep P₀ c₁) *
                    u₂.1))⁻¹ * (diagEmb s₁ * quadSigmaGL2Adele F d (componentRep P₀ c₁) * u₁.1) =
                    u₂.1⁻¹ * quadSigmaGL2Adele F d v * u₁.1 by group]
                exact (K1 (quadExtLevel F d 𝔫)).mul_mem ((K1 (quadExtLevel F d 𝔫)).mul_mem
                  ((K1 (quadExtLevel F d 𝔫)).inv_mem u₂.2) (quadSigmaGL2Adele_mem_K1 F 𝔫 hv)) u₁.2
      · obtain ⟨g, z, hg⟩ := Quotient.exact (hγ₁_cls.trans ho.symm)
        let s : GL (Fin 2) (quadExtField F d) := g⁻¹
        have hs_eq : s⁻¹ * γ₁ * quadSigmaGL2 F d s = (QuadTwistedQuot.out F o.out).1 * z.1⁻¹ := by
          dsimp only [s]; rw [inv_inv, map_inv, ← hg]; group
        have hz_pos : z.1 ∈ GL2Plus (quadExtField F d) :=
          detSign_eq_one_iff.mp (detSign_gl2CenterUnitsIn (quadExtLevel F d 𝔫) z.2)
        have hs_pos : s⁻¹ * γ₁ * quadSigmaGL2 F d s ∈ GL2Plus (quadExtField F d) := by
          rw [hs_eq]; exact mul_mem (QuadTwistedQuot.out F o.out).2 (inv_mem hz_pos)
        have hlift_s : liftSign F d (detSignF F d s) = detSign s :=
          liftSign_detSignF_eq_of_sigma_inv F h2 hσ
            (detSign_sigma_inv_of_twistedConj_GL2Plus F hγ₁ hs_pos)
        let q : GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫) :=
          QuotientGroup.mk (diagEmb s * quadSigmaGL2Adele F d (componentRep P₀ c))
        refine ⟨Quotient.mk _ (detSignF F d s, q), ?_⟩
        have h1 := quadDecompOf_spec F hσ P₀ 𝔫 (detSignF F d s, q)
        rcases hd1 : quadDecompOf F hσ P₀ 𝔫 (detSignF F d s, q) with ⟨c₁, s₁, u₁⟩
        rw [hd1] at h1; dsimp only at h1; obtain ⟨hs₁, hq₁⟩ := h1
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 (quadExtLevel F d 𝔫))
          (diagEmb s * quadSigmaGL2Adele F d (componentRep P₀ c))
        obtain ⟨hc, hδ⟩ := quadDecomp_unique F hσ P₀ 𝔫 (hs₁.trans hlift_s).symm (hq₁.trans hk₀).symm
        rw [Quotient.lift_mk]; dsimp only [quadEllOrbΦ₀]; simp only [hd1]
        have hs₁_pos := twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs₁
        change quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c₁ s₁ hs₁_pos = ⟨c, ⟨o, ho⟩⟩
        subst hc
        refine Eq.trans (quadEllMkOrb_eq F hσ P₀ 𝔫 hγ₁_cls c s s₁ hs_pos hs₁_pos hδ).symm ?_
        dsimp only [quadEllMkOrb]; congr 1; apply Subtype.ext; dsimp only
        rw [← Quotient.out_eq o]; apply Quotient.sound; refine ⟨1, ?_⟩
        dsimp only; rw [one_smul, ← QuadTwistedQuot.mk_out F o.out]
        apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]
        change (QuadTwistedQuot.out F o.out).1⁻¹ * (s⁻¹ * γ₁ * quadSigmaGL2 F d s) ∈
          gl2CenterUnitsIn (quadExtLevel F d 𝔫)
        rw [hs_eq, inv_mul_cancel_left]; exact (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).inv_mem z.2)

lemma quadEllOrbEquiv_out
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {γ₁ : GL (Fin 2) (quadExtField F d)}
    (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d))
    (hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c')
    (o_X : MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁)
      (SignVec F × (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)))) :
    quadEllOrbEquiv F h2 hσ P₀ 𝔫 hγ₁ hγ₁_cls o_X =
      quadEllOrbΦ₀ F hσ P₀ 𝔫 hγ₁ hγ₁_cls o_X.out := by
  conv_lhs => rw [← Quotient.out_eq o_X]
  rfl

end Lib.HilbertGalois
