module

public import Lib.HilbertGalois.Quaternion.GL2EllipticSign
public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedStabFinite
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Twisted determinant signs and projective twisted centralizer actions

* `liftSign`, `detSignF`: correspondence between `σ`-invariant sign vectors on `F₀ = quadExtField F d`
  and `SignVec F`.
* `exists_twistedConj_mem_GL2Plus`: every twisted elliptic class has a `GL₂⁺(F₀)` representative.
* `QuadPTGroup`, its actions on `SignVec F` and `GL₂(𝔸f_{F₀}) / K₁(𝔫₀)`, stabilizer cardinality
  `stabilizer_quadPT_coset_card`, and double-coset invariance `quadTwistedEllDoubleCoset_inv`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma scalar_comm_qbs {K : Type*} [Field K] (a : Kˣ) (M : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * M =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

private lemma diagEmb_scalar_comm_qbs {K : Type*} [Field K] [NumberField K]
    (a : Kˣ) (g : GL (Fin 2) (New.𝔸f K)) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * g =
      g * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := by
  apply Units.ext; ext i j
  simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_comm]

private lemma units_int_mul_self_qbs (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Lift a sign vector on `F` to a `σ`-invariant sign vector on `F₀ = quadExtField F d`. -/
def liftSign (d : ℕ) : SignVec F →* SignVec (quadExtField F d) where
  toFun ε w := ε (w.comap (algebraMap F (quadExtField F d)))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction of `detSign` on `GL₂(F₀)` along the section `quadPlaceSection F d`. -/
def detSignF (d : ℕ) [NumberField.IsTotallyReal (quadExtField F d)] :
    GL (Fin 2) (quadExtField F d) →* SignVec F where
  toFun s τ := detSign s (quadPlaceSection F d τ)
  map_one' := funext fun τ ↦ by simp
  map_mul' s₁ s₂ := funext fun τ ↦ by simp [map_mul]

variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

omit [NumberField F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma det_quadSigmaGL2 (s : GL (Fin 2) (quadExtField F d)) :
    ((quadSigmaGL2 F d s).det : quadExtField F d) =
      quadExtGalAut F d (s.det : quadExtField F d) := by
  change ((quadExtGalAut F d).toRingHom.mapMatrix
    (s : Matrix (Fin 2) (Fin 2) (quadExtField F d))).det = _
  rw [← RingHom.map_det]; rfl

lemma detSign_quadSigmaGL2 (s : GL (Fin 2) (quadExtField F d))
    (w : InfinitePlace (quadExtField F d)) :
    detSign (quadSigmaGL2 F d s) w = detSign s (quadSigmaInfPlace F d w) := by
  change sgn1 (realEmb w ((quadSigmaGL2 F d s).det : quadExtField F d)) =
    sgn1 (realEmb (quadSigmaInfPlace F d w) (s.det : quadExtField F d))
  rw [det_quadSigmaGL2, realEmb_quadSigmaInfPlace F w]; rfl

omit [NumberField.IsTotallyReal (quadExtField F d)] in
lemma liftSign_sigma (ε : SignVec F) (w : InfinitePlace (quadExtField F d)) :
    liftSign F d ε (quadSigmaInfPlace F d w) = liftSign F d ε w := by
  simp only [liftSign, MonoidHom.coe_mk, OneHom.coe_mk, comap_quadSigmaInfPlace]

omit [NumberField.IsTotallyReal (quadExtField F d)] in
lemma liftSign_section (ε : SignVec F) (τ : InfinitePlace F) :
    liftSign F d ε (quadPlaceSection F d τ) = ε τ := by
  simp only [liftSign, MonoidHom.coe_mk, OneHom.coe_mk, comap_quadPlaceSection]

lemma detSignF_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰) {a : GL (Fin 2) (quadExtField F d)}
    (ha : a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) : detSignF F d a = 1 :=
  funext fun τ ↦ by
    change detSign a (quadPlaceSection F d τ) = 1
    rw [detSign_gl2CenterUnitsIn (quadExtLevel F d 𝔫) ha]; rfl

lemma detSign_sigma_inv_of_projCentralizer (𝔫 : (Ideal (𝓞 F))⁰)
    {γ t : GL (Fin 2) (quadExtField F d)} (ht : t ∈ quadTwistedProjCentralizer F d 𝔫 γ)
    (w : InfinitePlace (quadExtField F d)) :
    detSign t (quadSigmaInfPlace F d w) = detSign t w := by
  have hz : detSign (t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹) = 1 :=
    detSign_gl2CenterUnitsIn (quadExtLevel F d 𝔫) ht
  have hw := congrFun hz w
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Pi.one_apply,
    detSign_quadSigmaGL2] at hw
  have hcancel : detSign t w * (detSign t (quadSigmaInfPlace F d w))⁻¹ = 1 := by
    calc detSign t w * (detSign t (quadSigmaInfPlace F d w))⁻¹
        = detSign t w * (detSign t (quadSigmaInfPlace F d w))⁻¹ *
            (detSign γ w * (detSign γ w)⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = detSign t w * detSign γ w * (detSign t (quadSigmaInfPlace F d w))⁻¹ *
            (detSign γ w)⁻¹ := by ac_rfl
      _ = 1 := hw
  exact (eq_of_mul_inv_eq_one hcancel).symm

lemma twistedConj_mem_GL2Plus_of_detSign_eq_liftSign
    {γ₁ s : GL (Fin 2) (quadExtField F d)} {ε : SignVec F}
    (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d)) (hs : detSign s = liftSign F d ε) :
    s⁻¹ * γ₁ * quadSigmaGL2 F d s ∈ GL2Plus (quadExtField F d) := by
  rw [← detSign_eq_one_iff]
  funext w
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Pi.one_apply,
    detSign_eq_one_iff.mpr hγ₁, detSign_quadSigmaGL2, hs, liftSign_sigma, mul_one, inv_mul_cancel]

lemma detSign_sigma_inv_of_twistedConj_GL2Plus
    {γ₁ s : GL (Fin 2) (quadExtField F d)} (hγ₁ : γ₁ ∈ GL2Plus (quadExtField F d))
    (hs : s⁻¹ * γ₁ * quadSigmaGL2 F d s ∈ GL2Plus (quadExtField F d))
    (w : InfinitePlace (quadExtField F d)) :
    detSign s (quadSigmaInfPlace F d w) = detSign s w := by
  have hw := congrFun (detSign_eq_one_iff.mpr hs) w
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Pi.one_apply,
    detSign_eq_one_iff.mpr hγ₁, detSign_quadSigmaGL2, mul_one] at hw
  exact (inv_mul_eq_one.mp hw).symm

variable [NumberField.IsTotallyReal F]

lemma liftSign_detSignF_eq_of_sigma_inv
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {s : GL (Fin 2) (quadExtField F d)}
    (hs : ∀ w : InfinitePlace (quadExtField F d),
      detSign s (quadSigmaInfPlace F d w) = detSign s w) :
    liftSign F d (detSignF F d s) = detSign s := by
  funext w
  obtain ⟨x, rfl⟩ := (quadPlacePairEquiv F h2 hσ).surjective w
  rcases x with τ | τ
  · rw [quadPlacePairEquiv_inl, liftSign_section]; rfl
  · rw [quadPlacePairEquiv_inr, liftSign_sigma, liftSign_section, hs]; rfl

lemma detSignF_eq_one_iff_mem_GL2Plus
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {s : GL (Fin 2) (quadExtField F d)}
    (hs : ∀ w : InfinitePlace (quadExtField F d),
      detSign s (quadSigmaInfPlace F d w) = detSign s w) :
    detSignF F d s = 1 ↔ s ∈ GL2Plus (quadExtField F d) := by
  rw [← detSign_eq_one_iff, ← liftSign_detSignF_eq_of_sigma_inv F h2 hσ hs]
  refine ⟨fun h ↦ by rw [h, map_one], fun h ↦ funext fun τ ↦ ?_⟩
  have hτ := congrFun h (quadPlaceSection F d τ)
  rwa [liftSign_section] at hτ

/-- Every twisted elliptic matrix in `GL₂(F₀)` is twisted-conjugate to one in `GL₂⁺(F₀)`. -/
theorem exists_twistedConj_mem_GL2Plus
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {γ₀ : GL (Fin 2) (quadExtField F d)} (hγ₀ : IsQuadTwistedElliptic F d γ₀) :
    ∃ t₀ : GL (Fin 2) (quadExtField F d),
      t₀ * γ₀ * (quadSigmaGL2 F d t₀)⁻¹ ∈ GL2Plus (quadExtField F d) := by
  have hγ₀_inv : ∀ w : InfinitePlace (quadExtField F d),
      detSign γ₀ (quadSigmaInfPlace F d w) = detSign γ₀ w := fun w ↦ by
    obtain ⟨t, D, ⟨_, hD⟩, hell⟩ := hγ₀
    have hDpos : 0 < realEmb (w.comap (algebraMap F (quadExtField F d))) D := by
      nlinarith [hell (w.comap (algebraMap F (quadExtField F d))),
        sq_nonneg (realEmb (w.comap (algebraMap F (quadExtField F d))) t)]
    have hprod_pos : 0 < realEmb w (γ₀.det : quadExtField F d) *
        realEmb (quadSigmaInfPlace F d w) (γ₀.det : quadExtField F d) := by
      rw [realEmb_quadSigmaInfPlace F w, RingHom.comp_apply, ← map_mul]
      change 0 < realEmb w ((γ₀.det : quadExtField F d) *
        quadExtGalAut F d (γ₀.det : quadExtField F d))
      rw [← det_quadSigmaGL2 F γ₀, ← Units.val_mul, ← map_mul,
        show γ₀ * quadSigmaGL2 F d γ₀ = quadTwistedNormGL2 F d γ₀ from rfl, ← hD,
        realEmb_algebraMap_comap]
      exact hDpos
    have h1 : sgn1 (realEmb w (γ₀.det : quadExtField F d)) *
        sgn1 (realEmb (quadSigmaInfPlace F d w) (γ₀.det : quadExtField F d)) = 1 := by
      rw [← sgn1_mul ((map_ne_zero _).mpr γ₀.det.ne_zero) ((map_ne_zero _).mpr γ₀.det.ne_zero)]
      dsimp only [sgn1]; simp only [hprod_pos, ite_true]
    change sgn1 _ = sgn1 _
    calc sgn1 (realEmb (quadSigmaInfPlace F d w) (γ₀.det : quadExtField F d))
        = sgn1 (realEmb w (γ₀.det : quadExtField F d)) *
            (sgn1 (realEmb w (γ₀.det : quadExtField F d)) *
              sgn1 (realEmb (quadSigmaInfPlace F d w) (γ₀.det : quadExtField F d))) := by
          rw [← mul_assoc, units_int_mul_self_qbs, one_mul]
      _ = sgn1 (realEmb w (γ₀.det : quadExtField F d)) := by rw [h1, mul_one]
  let ε₀ : SignVec (quadExtField F d) := fun w ↦
    match (quadPlacePairEquiv F h2 hσ).symm w with
    | Sum.inl _ => detSign γ₀ w
    | Sum.inr _ => 1
  obtain ⟨t₀, ht₀⟩ := detSign_surjective (F := quadExtField F d) ε₀
  refine ⟨t₀, detSign_eq_one_iff.mp (funext fun w ↦ ?_)⟩
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Pi.one_apply, detSign_quadSigmaGL2, ht₀]
  obtain ⟨x, rfl⟩ := (quadPlacePairEquiv F h2 hσ).surjective w
  rcases x with τ | τ
  · have h1 : ε₀ (quadPlaceSection F d τ) = detSign γ₀ (quadPlaceSection F d τ) := by
      dsimp only [ε₀]; rw [← quadPlacePairEquiv_inl F h2 hσ τ, Equiv.symm_apply_apply]
    have h2' : ε₀ (quadSigmaInfPlace F d (quadPlaceSection F d τ)) = 1 := by
      dsimp only [ε₀]; rw [← quadPlacePairEquiv_inr F h2 hσ τ, Equiv.symm_apply_apply]
    rw [quadPlacePairEquiv_inl, h1, h2', inv_one, mul_one, units_int_mul_self_qbs]
  · have h1 : ε₀ (quadSigmaInfPlace F d (quadPlaceSection F d τ)) = 1 := by
      dsimp only [ε₀]; rw [← quadPlacePairEquiv_inr F h2 hσ τ, Equiv.symm_apply_apply]
    have h2' : ε₀ (quadPlaceSection F d τ) = detSign γ₀ (quadPlaceSection F d τ) := by
      dsimp only [ε₀]; rw [← quadPlacePairEquiv_inl F h2 hσ τ, Equiv.symm_apply_apply]
    rw [quadPlacePairEquiv_inr, quadSigmaInfPlace_involutive F hσ, h1, h2', hγ₀_inv, one_mul,
      mul_inv_cancel]

/-- Projective twisted centralizer `T_{γ,σ} / Z_{K₁(𝔫₀)}`. -/
def QuadPTGroup (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) : Type :=
  quadTwistedProjCentralizer F d 𝔫 γ ⧸
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (quadTwistedProjCentralizer F d 𝔫 γ)

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
instance instGroupQuadPTGroup (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    Group (QuadPTGroup F d 𝔫 γ) :=
  inferInstanceAs (Group (quadTwistedProjCentralizer F d 𝔫 γ ⧸
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (quadTwistedProjCentralizer F d 𝔫 γ)))

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
def QuadPTGroup.mk {𝔫 : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) (quadExtField F d)}
    (t : quadTwistedProjCentralizer F d 𝔫 γ) : QuadPTGroup F d 𝔫 γ :=
  (QuotientGroup.mk t : quadTwistedProjCentralizer F d 𝔫 γ ⧸
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (quadTwistedProjCentralizer F d 𝔫 γ))

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
def QuadPTGroup.out {𝔫 : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) (quadExtField F d)}
    (q : QuadPTGroup F d 𝔫 γ) : quadTwistedProjCentralizer F d 𝔫 γ :=
  Quotient.out (q : quadTwistedProjCentralizer F d 𝔫 γ ⧸
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (quadTwistedProjCentralizer F d 𝔫 γ))

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma QuadPTGroup.mk_out {𝔫 : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) (quadExtField F d)}
    (q : QuadPTGroup F d 𝔫 γ) : QuadPTGroup.mk F (QuadPTGroup.out F q) = q :=
  QuotientGroup.out_eq' (q : quadTwistedProjCentralizer F d 𝔫 γ ⧸
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (quadTwistedProjCentralizer F d 𝔫 γ))

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma QuadPTGroup.mk_mul {𝔫 : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) (quadExtField F d)}
    (t₁ t₂ : quadTwistedProjCentralizer F d 𝔫 γ) :
    QuadPTGroup.mk F (t₁ * t₂) = QuadPTGroup.mk F t₁ * QuadPTGroup.mk F t₂ :=
  rfl

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma QuadPTGroup.eq_iff {𝔫 : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) (quadExtField F d)}
    {t₁ t₂ : quadTwistedProjCentralizer F d 𝔫 γ} :
    QuadPTGroup.mk F t₁ = QuadPTGroup.mk F t₂ ↔
      t₁.1⁻¹ * t₂.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) :=
  QuotientGroup.eq.trans Subgroup.mem_subgroupOf

omit [NumberField.IsTotallyReal F] in
/-- Sign character `QuadPTGroup →* SignVec F`. -/
def quadDetSignPT (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    QuadPTGroup F d 𝔫 γ →* SignVec F :=
  QuotientGroup.lift _ ((detSignF F d).comp (quadTwistedProjCentralizer F d 𝔫 γ).subtype)
    fun _ ht ↦ detSignF_gl2CenterUnitsIn F 𝔫 (Subgroup.mem_subgroupOf.mp ht)

omit [NumberField.IsTotallyReal F] in
instance instMulActionQuadPTSign (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    MulAction (QuadPTGroup F d 𝔫 γ) (SignVec F) where
  smul q ε := quadDetSignPT F 𝔫 γ q * ε
  one_smul ε := by change quadDetSignPT F 𝔫 γ 1 * ε = ε; rw [map_one, one_mul]
  mul_smul q₁ q₂ ε := by
    change quadDetSignPT F 𝔫 γ (q₁ * q₂) * ε = quadDetSignPT F 𝔫 γ q₁ * (quadDetSignPT F 𝔫 γ q₂ * ε)
    rw [map_mul, mul_assoc]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
instance instMulActionQuadPTCoset (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    MulAction (QuadPTGroup F d 𝔫 γ)
      (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)) where
  smul q x := Quotient.liftOn₂'
    (q : quadTwistedProjCentralizer F d 𝔫 γ ⧸
      (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (quadTwistedProjCentralizer F d 𝔫 γ))
    x (fun t g ↦ QuotientGroup.mk (diagEmb t.1 * g))
    (fun t₁ g₁ t₂ g₂ ht hg ↦ QuotientGroup.eq.mpr <| by
      obtain ⟨⟨α, hα⟩, haK⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp ht)
      have ht₂ : t₂.1 = t₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
        have h1 : t₁.1⁻¹ * t₂.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
        rw [← h1]; group
      show (diagEmb t₁.1 * g₁)⁻¹ * (diagEmb t₂.1 * g₂) ∈ K1 (quadExtLevel F d 𝔫)
      rw [ht₂, map_mul, mul_assoc (diagEmb t₁.1), diagEmb_scalar_comm_qbs α g₂,
        show (diagEmb t₁.1 * g₁)⁻¹ *
            (diagEmb t₁.1 * (g₂ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α))) =
          (g₁⁻¹ * g₂) * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) by group]
      exact (K1 (quadExtLevel F d 𝔫)).mul_mem (QuotientGroup.leftRel_apply.mp hg) (hα ▸ haK))
  one_smul x := QuotientGroup.induction_on x fun g ↦ by
    change QuotientGroup.mk (diagEmb 1 * g) = QuotientGroup.mk g; simp
  mul_smul q₁ q₂ x := by
    obtain ⟨t₁, rfl⟩ : ∃ t₁, QuadPTGroup.mk F t₁ = q₁ := ⟨_, QuadPTGroup.mk_out F q₁⟩
    obtain ⟨t₂, rfl⟩ : ∃ t₂, QuadPTGroup.mk F t₂ = q₂ := ⟨_, QuadPTGroup.mk_out F q₂⟩
    induction x using QuotientGroup.induction_on with | H g =>
    rw [← QuadPTGroup.mk_mul]
    change QuotientGroup.mk (diagEmb (t₁.1 * t₂.1) * g) =
      QuotientGroup.mk (diagEmb t₁.1 * (diagEmb t₂.1 * g))
    rw [map_mul, mul_assoc]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma stabilizer_quadPT_coset_card (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    Nat.card (MulAction.stabilizer (QuadPTGroup F d 𝔫 γ)
        (QuotientGroup.mk (s := K1 (quadExtLevel F d 𝔫)) g)) =
      quadTwistedEllStabCard F d 𝔫 γ g := by
  let S : Subgroup (GL (Fin 2) (quadExtField F d)) :=
    quadTwistedProjCentralizer F d 𝔫 γ ⊓
      ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj g).toMonoidHom).comap diagEmb
  let ψ : S →* MulAction.stabilizer (QuadPTGroup F d 𝔫 γ)
      (QuotientGroup.mk (s := K1 (quadExtLevel F d 𝔫)) g) :=
    { toFun := fun t ↦ ⟨QuadPTGroup.mk F ⟨t.1, t.2.1⟩, QuotientGroup.eq.mpr <| by
        obtain ⟨u, hu, hu_eq⟩ := t.2.2; have h1 : g * u * g⁻¹ = diagEmb t.1 := hu_eq
        rw [show (diagEmb t.1 * g)⁻¹ * g = u⁻¹ by rw [← h1]; group]
        exact (K1 (quadExtLevel F d 𝔫)).inv_mem hu⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨t, rfl⟩ : ∃ t, QuadPTGroup.mk F t = q := ⟨_, QuadPTGroup.mk_out F q⟩
    have hmem : g⁻¹ * diagEmb t.1 * g ∈ K1 (quadExtLevel F d 𝔫) := by
      rw [show g⁻¹ * diagEmb t.1 * g = ((diagEmb t.1 * g)⁻¹ * g)⁻¹ by group]
      exact (K1 (quadExtLevel F d 𝔫)).inv_mem (QuotientGroup.eq.mp hq)
    exact ⟨⟨t.1, t.2, ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩⟩, rfl⟩
  have hker : ψ.ker = (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf S := by
    ext t; simp only [MonoidHom.mem_ker, Subtype.ext_iff, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
      OneMemClass.coe_one, Subgroup.mem_subgroupOf]
    exact (QuadPTGroup.eq_iff F (t₂ := 1)).trans (by simp)
  exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)).toEquiv).symm

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma quadTwistedEllDoubleCoset_inv (𝔫 : (Ideal (𝓞 F))⁰) {γ : GL (Fin 2) (quadExtField F d)}
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    {g₁ g₂ : GL (Fin 2) (New.𝔸f (quadExtField F d))}
    (hrel : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ).r g₁ g₂) :
    φ (g₂⁻¹ * diagEmb γ * quadSigmaGL2Adele F d g₂) =
        φ (g₁⁻¹ * diagEmb γ * quadSigmaGL2Adele F d g₁) ∧
      quadTwistedEllStabCard F d 𝔫 γ g₂ = quadTwistedEllStabCard F d 𝔫 γ g₁ := by
  obtain ⟨t, u, rfl⟩ := hrel
  obtain ⟨⟨α, hα⟩, hαK⟩ := (quadTwistedProjCentralizer F d 𝔫 γ).inv_mem t.2
  have hconj_t : t.1⁻¹ * γ * quadSigmaGL2 F d t.1 =
      γ * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have h1 : t.1⁻¹ * γ * (quadSigmaGL2 F d t.1⁻¹)⁻¹ * γ⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    rw [map_inv, inv_inv] at h1
    rw [← scalar_comm_qbs, ← h1]; group
  have hφ_eq : φ ((diagEmb t.1 * g₁ * u.1)⁻¹ * diagEmb γ *
        quadSigmaGL2Adele F d (diagEmb t.1 * g₁ * u.1)) =
      φ (g₁⁻¹ * diagEmb γ * quadSigmaGL2Adele F d g₁) := by
    rw [show (diagEmb t.1 * g₁ * u.1)⁻¹ * diagEmb γ *
          quadSigmaGL2Adele F d (diagEmb t.1 * g₁ * u.1) =
        u.1⁻¹ * (g₁⁻¹ * diagEmb (t.1⁻¹ * γ * quadSigmaGL2 F d t.1) *
          quadSigmaGL2Adele F d g₁) * quadSigmaGL2Adele F d u.1 by
      simp only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb]; group,
      hφ.2.1 _ (quadSigmaGL2Adele_mem_K1 F 𝔫 u.2),
      hφ.1 _ ((K1 (quadExtLevel F d 𝔫)).inv_mem u.2), hconj_t, map_mul,
      show g₁⁻¹ * (diagEmb γ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) *
          quadSigmaGL2Adele F d g₁ =
        (g₁⁻¹ * diagEmb γ * quadSigmaGL2Adele F d g₁) *
          diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) by
        rw [mul_assoc (g₁⁻¹), mul_assoc (diagEmb γ), diagEmb_scalar_comm_qbs]; group]
    exact hφ.2.1 _ (hα ▸ hαK) _
  have hcard_eq : quadTwistedEllStabCard F d 𝔫 γ (diagEmb t.1 * g₁ * u.1) =
      quadTwistedEllStabCard F d 𝔫 γ g₁ := by
    rw [← stabilizer_quadPT_coset_card F 𝔫 γ (diagEmb t.1 * g₁ * u.1),
      ← stabilizer_quadPT_coset_card F 𝔫 γ g₁]
    exact (stabilizer_conj_card ⟨QuadPTGroup.mk F t, QuotientGroup.eq.mpr (by
      rw [show (diagEmb t.1 * g₁)⁻¹ * (diagEmb t.1 * g₁ * u.1) = u.1 by group]
      exact u.2)⟩).symm
  exact ⟨hφ_eq, hcard_eq⟩

end Lib.HilbertGalois
