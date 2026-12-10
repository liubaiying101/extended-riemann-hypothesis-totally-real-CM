module

public import Lib.HilbertGalois.Quaternion.QuadTwistedEllBookSign
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.GL2EllipticBijection
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Lib.HilbertModularForms.Analytic.Components
import Mathlib.Tactic.Lemma

/-!
# Twisted sign-coset decomposition and stabilizer cardinality matching

Twisted analogue of the first half of `GL2EllipticBijection`:
* `exists_quadDecomp_of_sign_coset`, `quadDecompOf`, `quadDecompOf_spec`, `quadDecomp_unique`:
  decomposition `q.out = diagEmb s * σ(g_c) * u` with `detSign s = liftSign F d ε`.
* `quadOrbit_out_rep`: orbit representative expansion `σ(δ) * γ₁ * δ⁻¹ * a`.
* `stabilizer_quadPT_pair_card`: matching of `projGamma`-stabilizers on `QuadTwistedQuot` with
  `QuadPTGroup`-stabilizers on `SignVec F × (GL₂(𝔸f_{F₀}) / K₁(𝔫₀))`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

lemma exists_quadDecomp_of_sign_coset
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (ε : SignVec F) (q : GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)) :
    ∃ (c : NarrowClassGroup (quadExtField F d)) (s : GL (Fin 2) (quadExtField F d))
      (u : K1 (quadExtLevel F d 𝔫)),
      detSign s = liftSign F d ε ∧
        diagEmb s * quadSigmaGL2Adele F d (componentRep P₀ c) * u.1 = q.out := by
  obtain ⟨s₀, hs₀⟩ := detSign_surjective (F := quadExtField F d) (liftSign F d ε)
  obtain ⟨c, ⟨γ, hγ, u, hu, hdec⟩, -⟩ := exists_eq_mul_componentRep_mul P₀ (quadExtLevel F d 𝔫)
    (quadSigmaGL2Adele F d ((diagEmb s₀)⁻¹ * q.out))
  have hdec' := congrArg (quadSigmaGL2Adele F d) hdec
  simp only [map_mul, quadSigmaGL2Adele_diagEmb, quadSigmaGL2Adele_involutive F hσ] at hdec'
  refine ⟨c, s₀ * quadSigmaGL2 F d γ, ⟨quadSigmaGL2Adele F d u, quadSigmaGL2Adele_mem_K1 F 𝔫 hu⟩,
    by rw [map_mul, hs₀, detSign_eq_one_iff.mpr (quadSigmaGL2_mem_GL2Plus F hγ), mul_one], ?_⟩
  rw [map_mul, mul_assoc (diagEmb s₀), mul_assoc (diagEmb s₀), ← hdec']; group

def quadDecompOf
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (p : SignVec F × (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫))) :
    NarrowClassGroup (quadExtField F d) × GL (Fin 2) (quadExtField F d) ×
      K1 (quadExtLevel F d 𝔫) :=
  let h := exists_quadDecomp_of_sign_coset F hσ P₀ 𝔫 p.1 p.2
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

lemma quadDecompOf_spec
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (p : SignVec F × (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫))) :
    let dc := quadDecompOf F hσ P₀ 𝔫 p
    detSign dc.2.1 = liftSign F d p.1 ∧
      diagEmb dc.2.1 * quadSigmaGL2Adele F d (componentRep P₀ dc.1) * dc.2.2.1 = p.2.out :=
  (exists_quadDecomp_of_sign_coset F hσ P₀ 𝔫 p.1 p.2).choose_spec.choose_spec.choose_spec

lemma quadDecomp_unique
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {c₁ c₂ : NarrowClassGroup (quadExtField F d)}
    {s₁ s₂ : GL (Fin 2) (quadExtField F d)} {u₁ u₂ : K1 (quadExtLevel F d 𝔫)}
    (hs : detSign s₁ = detSign s₂)
    (hg : diagEmb s₁ * quadSigmaGL2Adele F d (componentRep P₀ c₁) * u₁.1 =
      diagEmb s₂ * quadSigmaGL2Adele F d (componentRep P₀ c₂) * u₂.1) :
    c₁ = c₂ ∧ quadSigmaGL2 F d (s₁⁻¹ * s₂) ∈ Gamma P₀ (quadExtLevel F d 𝔫) c₁ := by
  have hσs : detSign (quadSigmaGL2 F d s₁) = detSign (quadSigmaGL2 F d s₂) :=
    funext fun w ↦ by rw [detSign_quadSigmaGL2, detSign_quadSigmaGL2, hs]
  have hσg := congrArg (quadSigmaGL2Adele F d) hg
  simp only [map_mul, quadSigmaGL2Adele_diagEmb, quadSigmaGL2Adele_involutive F hσ] at hσg
  have hres := decomp_unique P₀ (quadExtLevel F d 𝔫)
    (u₁ := ⟨quadSigmaGL2Adele F d u₁.1, quadSigmaGL2Adele_mem_K1 F 𝔫 u₁.2⟩)
    (u₂ := ⟨quadSigmaGL2Adele F d u₂.1, quadSigmaGL2Adele_mem_K1 F 𝔫 u₂.2⟩) hσs hσg
  exact ⟨hres.1, by simpa only [map_mul, map_inv] using hres.2⟩

omit [NumberField.IsTotallyReal (quadExtField F d)] in
lemma quadOrbit_out_rep
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d)) (γ₁ : GL2Plus (quadExtField F d))
    (o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫))
    (ho : o = Quotient.mk (MulAction.orbitRel (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫)) (QuadTwistedQuot.mk F 𝔫 γ₁)) :
    ∃ (δ : Gamma P₀ (quadExtLevel F d 𝔫) c) (a : GL (Fin 2) (quadExtField F d)),
      a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) ∧
        (QuadTwistedQuot.out F o.out).1 = quadSigmaGL2 F d δ.1 * γ₁.1 * δ.1⁻¹ * a := by
  subst ho
  obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact
    (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫)) (QuadTwistedQuot.mk F 𝔫 γ₁))))
  induction q using QuotientGroup.induction_on with
  | H δ =>
    rw [quadTwisted_mk_smul, ← QuadTwistedQuot.mk_out F (Quotient.mk _ _).out] at hq
    have hmem : (quadTwistedConjPlus F ⟨δ.1, δ.2.1⟩ γ₁).1⁻¹ *
        (QuadTwistedQuot.out F (Quotient.mk _ (QuadTwistedQuot.mk F 𝔫 γ₁)).out).1 ∈
          gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
    refine ⟨δ, _, hmem, ?_⟩
    dsimp only [quadTwistedConjPlus]; group

variable [NumberField.IsTotallyReal F]

lemma stabilizer_quadPT_pair_card
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {γ₁ : GL (Fin 2) (quadExtField F d)} (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d))
    {c : NarrowClassGroup (quadExtField F d)} {s : GL (Fin 2) (quadExtField F d)}
    {u : K1 (quadExtLevel F d 𝔫)} {ε : SignVec F}
    {q : GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)}
    (hs : detSign s = liftSign F d ε)
    (hq : diagEmb s * quadSigmaGL2Adele F d (componentRep P₀ c) * u.1 = q.out) :
    Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot.mk F 𝔫 ⟨s⁻¹ * γ₁ * quadSigmaGL2 F d s,
          twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs⟩)) =
      Nat.card (MulAction.stabilizer (QuadPTGroup F d 𝔫 γ₁) (ε, q)) := by
  let γ₂_plus : GL2Plus (quadExtField F d) :=
    ⟨s⁻¹ * γ₁ * quadSigmaGL2 F d s, twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁ hs⟩
  let y : QuadTwistedQuot F d 𝔫 := QuadTwistedQuot.mk F 𝔫 γ₂_plus
  have hmem_iff (δ : Gamma P₀ (quadExtLevel F d 𝔫) c) :
      (QuotientGroup.mk δ : projGamma P₀ (quadExtLevel F d 𝔫) c) ∈
          MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) y ↔
        s * quadSigmaGL2 F d δ.1 * s⁻¹ ∈ quadTwistedProjCentralizer F d 𝔫 γ₁ := by
    rw [MulAction.mem_stabilizer_iff]
    dsimp only [y]
    rw [quadTwisted_mk_smul]
    change (QuotientGroup.mk (quadTwistedConjPlus F ⟨δ.1, δ.2.1⟩ γ₂_plus) :
        GL2PlusQuot (quadExtLevel F d 𝔫)) = QuotientGroup.mk γ₂_plus ↔ _
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    set γ₂ := s⁻¹ * γ₁ * quadSigmaGL2 F d s
    change (quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹)⁻¹ * γ₂ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) ↔
      (s * quadSigmaGL2 F d δ.1 * s⁻¹) * γ₁ *
        (quadSigmaGL2 F d (s * quadSigmaGL2 F d δ.1 * s⁻¹))⁻¹ * γ₁⁻¹ ∈
        gl2CenterUnitsIn (quadExtLevel F d 𝔫)
    have hinv_mem : ((quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹)⁻¹ * γ₂ ∈
          gl2CenterUnitsIn (quadExtLevel F d 𝔫)) ↔
        ((quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹) * γ₂⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) := by
      have h1 : (quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹) * γ₂⁻¹ =
          (quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹) *
            ((quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹)⁻¹ * γ₂)⁻¹ *
            (quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹)⁻¹ := by group
      have h2' : (quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹)⁻¹ * γ₂ =
          ((quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹)⁻¹ *
            ((quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹) * γ₂⁻¹) *
            (quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹))⁻¹ := by group
      exact ⟨fun h ↦ h1 ▸ (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _
          ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).inv_mem h) _,
        fun h ↦ h2' ▸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).inv_mem
          ((instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ h _)⟩
    rw [hinv_mem, show (s * quadSigmaGL2 F d δ.1 * s⁻¹) * γ₁ *
          (quadSigmaGL2 F d (s * quadSigmaGL2 F d δ.1 * s⁻¹))⁻¹ * γ₁⁻¹ =
        s * ((quadSigmaGL2 F d δ.1 * γ₂ * δ.1⁻¹) * γ₂⁻¹) * s⁻¹ by
      simp only [γ₂, map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group]
    exact ⟨fun h ↦ (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ h s,
      fun h ↦ by simpa [mul_assoc] using
        (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ h s⁻¹⟩
  have hstab_PT (t : quadTwistedProjCentralizer F d 𝔫 γ₁) :
      QuadPTGroup.mk F t ∈ MulAction.stabilizer (QuadPTGroup F d 𝔫 γ₁) (ε, q) ↔
        quadSigmaGL2 F d (s⁻¹ * t.1 * s) ∈ Gamma P₀ (quadExtLevel F d 𝔫) c := by
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]; constructor
    · rintro ⟨hε, hq'⟩
      have hdtF : detSignF F d t.1 = 1 := mul_right_cancel (b := ε)
        (by change detSignF F d t.1 * ε = ε at hε; exact hε.trans (one_mul ε).symm)
      have ht_pos : t.1 ∈ GL2Plus (quadExtField F d) :=
        (detSignF_eq_one_iff_mem_GL2Plus F h2 hσ
          (detSign_sigma_inv_of_projCentralizer F 𝔫 t.2)).mp hdtF
      have hpos : quadSigmaGL2 F d (s⁻¹ * t.1 * s) ∈ GL2Plus (quadExtField F d) :=
        quadSigmaGL2_mem_GL2Plus F (detSign_eq_one_iff.mp
          (by rw [map_mul, map_mul, map_inv, detSign_eq_one_iff.mpr ht_pos, mul_one, inv_mul_cancel]))
      have hq'' : (diagEmb t.1 * q.out)⁻¹ * q.out ∈ K1 (quadExtLevel F d 𝔫) := QuotientGroup.eq.mp (by
        have h1 : QuadPTGroup.mk F t •
            QuotientGroup.mk (s := K1 (quadExtLevel F d 𝔫)) q.out = QuotientGroup.mk q.out := by
          simpa [QuotientGroup.out_eq'] using hq'
        exact h1)
      let wK := u.1 * ((diagEmb t.1 * q.out)⁻¹ * q.out)⁻¹ * u.1⁻¹
      have hwK : wK ∈ K1 (quadExtLevel F d 𝔫) :=
        (K1 (quadExtLevel F d 𝔫)).mul_mem ((K1 (quadExtLevel F d 𝔫)).mul_mem u.2
          ((K1 (quadExtLevel F d 𝔫)).inv_mem hq'')) ((K1 (quadExtLevel F d 𝔫)).inv_mem u.2)
      refine ⟨hpos, quadSigmaGL2Adele F d wK, quadSigmaGL2Adele_mem_K1 F 𝔫 hwK, ?_⟩
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
      have hwK_eq : quadSigmaGL2Adele F d (componentRep P₀ c) * wK *
          (quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ = diagEmb (s⁻¹ * t.1 * s) := by
        simp only [wK, ← hq, map_mul, map_inv]; group
      have hσ_eq := congrArg (quadSigmaGL2Adele F d) hwK_eq
      simpa only [map_mul, map_inv, quadSigmaGL2Adele_involutive F hσ,
        quadSigmaGL2Adele_diagEmb] using hσ_eq
    · intro hδ
      have hsts_pos : s⁻¹ * t.1 * s ∈ GL2Plus (quadExtField F d) := by
        have h1 := quadSigmaGL2_mem_GL2Plus F hδ.1
        rwa [quadSigmaGL2_involutive F hσ] at h1
      have hdt : detSign t.1 = 1 := by
        have h1 := detSign_eq_one_iff.mpr hsts_pos; rw [map_mul, map_mul, map_inv] at h1
        exact mul_left_cancel (a := (detSign s)⁻¹)
          (mul_right_cancel (b := detSign s) (by simpa [mul_assoc] using h1))
      have hdtF : detSignF F d t.1 = 1 := funext fun τ ↦ by
        change detSign t.1 (quadPlaceSection F d τ) = 1; rw [hdt]; rfl
      refine ⟨by change detSignF F d t.1 * ε = ε; rw [hdtF, one_mul], ?_⟩
      obtain ⟨v, hv, hv_eq⟩ := hδ.2
      have hv_eq' : componentRep P₀ c * v * (componentRep P₀ c)⁻¹ =
          diagEmb (quadSigmaGL2 F d (s⁻¹ * t.1 * s)) := hv_eq
      have hσv_eq := congrArg (quadSigmaGL2Adele F d) hv_eq'
      simp only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb,
        quadSigmaGL2_involutive F hσ] at hσv_eq
      have ht_eq : diagEmb t.1 = diagEmb s * quadSigmaGL2Adele F d (componentRep P₀ c) *
          quadSigmaGL2Adele F d v * (quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          (diagEmb s)⁻¹ := by
        rw [show diagEmb t.1 = diagEmb s * ((diagEmb s)⁻¹ * diagEmb t.1 * diagEmb s) *
            (diagEmb s)⁻¹ by group, ← hσv_eq]; group
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      change QuotientGroup.mk (diagEmb t.1 * q.out) = QuotientGroup.mk q.out
      exact QuotientGroup.eq.mpr (by
        rw [show (diagEmb t.1 * q.out)⁻¹ * q.out =
            u.1⁻¹ * (quadSigmaGL2Adele F d v)⁻¹ * u.1 by rw [← hq, ht_eq]; group]
        exact (K1 (quadExtLevel F d 𝔫)).mul_mem ((K1 (quadExtLevel F d 𝔫)).mul_mem
          ((K1 (quadExtLevel F d 𝔫)).inv_mem u.2)
          ((K1 (quadExtLevel F d 𝔫)).inv_mem (quadSigmaGL2Adele_mem_K1 F 𝔫 hv))) u.2)
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨QuadPTGroup.mk F ⟨s * quadSigmaGL2 F d x.1.out.1 * s⁻¹,
          (hmem_iff _).mp (by rw [QuotientGroup.out_eq']; exact x.2)⟩,
        (hstab_PT _).mpr (by
          simp only [show s⁻¹ * (s * quadSigmaGL2 F d x.1.out.1 * s⁻¹) * s =
            quadSigmaGL2 F d x.1.out.1 by group, quadSigmaGL2_involutive F hσ]
          exact x.1.out.2)⟩
      invFun := fun x ↦ ⟨QuotientGroup.mk ⟨quadSigmaGL2 F d (s⁻¹ * (QuadPTGroup.out F x.1).1 * s),
          (hstab_PT _).mp (by rw [QuadPTGroup.mk_out]; exact x.2)⟩,
        (hmem_iff _).mpr (by
          simp only [quadSigmaGL2_involutive F hσ,
            show s * (s⁻¹ * (QuadPTGroup.out F x.1).1 * s) * s⁻¹ =
              (QuadPTGroup.out F x.1).1 by group]
          exact (QuadPTGroup.out F x.1).2)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; conv_rhs => rw [← QuotientGroup.out_eq' x.1]
        apply QuotientGroup.eq.mpr; refine Subgroup.mem_subgroupOf.mpr ?_
        let t_x : quadTwistedProjCentralizer F d 𝔫 γ₁ :=
          ⟨s * quadSigmaGL2 F d x.1.out.1 * s⁻¹,
            (hmem_iff _).mp (by rw [QuotientGroup.out_eq']; exact x.2)⟩
        have hmem := (QuadPTGroup.eq_iff F).mp (QuadPTGroup.mk_out F (QuadPTGroup.mk F t_x))
        change (quadSigmaGL2 F d (s⁻¹ * (QuadPTGroup.out F (QuadPTGroup.mk F t_x)).1 * s))⁻¹ *
            x.1.out.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)
        rw [show (quadSigmaGL2 F d (s⁻¹ * (QuadPTGroup.out F (QuadPTGroup.mk F t_x)).1 * s))⁻¹ *
              x.1.out.1 =
            quadSigmaGL2 F d (s⁻¹ * ((QuadPTGroup.out F (QuadPTGroup.mk F t_x)).1⁻¹ * t_x.1) * s) by
          simp only [t_x, map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group]
        exact quadSigmaGL2_mem_gl2CenterUnitsIn F 𝔫
          ((instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ hmem s⁻¹)
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only; conv_rhs => rw [← QuadPTGroup.mk_out F x.1]
        apply (QuadPTGroup.eq_iff F).mpr
        let δ_x : Gamma P₀ (quadExtLevel F d 𝔫) c :=
          ⟨quadSigmaGL2 F d (s⁻¹ * (QuadPTGroup.out F x.1).1 * s),
            (hstab_PT _).mp (by rw [QuadPTGroup.mk_out]; exact x.2)⟩
        have hmem := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq'
          (QuotientGroup.mk δ_x : projGamma P₀ (quadExtLevel F d 𝔫) c)))
        change (s * quadSigmaGL2 F d (QuotientGroup.mk δ_x :
              projGamma P₀ (quadExtLevel F d 𝔫) c).out.1 * s⁻¹)⁻¹ * (QuadPTGroup.out F x.1).1 ∈
          gl2CenterUnitsIn (quadExtLevel F d 𝔫)
        rw [show (s * quadSigmaGL2 F d (QuotientGroup.mk δ_x :
                projGamma P₀ (quadExtLevel F d 𝔫) c).out.1 * s⁻¹)⁻¹ * (QuadPTGroup.out F x.1).1 =
            s * quadSigmaGL2 F d ((QuotientGroup.mk δ_x :
              projGamma P₀ (quadExtLevel F d 𝔫) c).out.1⁻¹ * δ_x.1) * s⁻¹ by
          simp only [δ_x, map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group]
        exact (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _
          (quadSigmaGL2_mem_gl2CenterUnitsIn F 𝔫 hmem) s }

end Lib.HilbertGalois
