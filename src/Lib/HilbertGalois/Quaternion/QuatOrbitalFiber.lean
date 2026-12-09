module

public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Per-class, per-double-coset orbital unfolding for definite quaternion algebras

Split from `EllipticOrbitalUnfolding.lean`: centralizer/stabilizer lemmas and
`quatOrbital_per_class_per_doubleCoset`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
theorem quat_mem_cosetStab_iff {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {g : D.QuatAdelic}
    {γ : D.Carrierˣ} : γ ∈ D.cosetStab K g ↔ g⁻¹ * D.diagEmb γ * g ∈ K := by
  change D.diagEmb γ ∈ K.map (MulAut.conj g).toMonoidHom ↔ _
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨u, _, h⟩ ↦ by rwa [show g⁻¹ * D.diagEmb γ * g = u by rw [← h]; group], fun h ↦ ⟨_, h, by group⟩⟩
omit [NumberField F] [IsTotallyReal F] in
theorem quat_center_comm (D : QuatAlg F) {z : D.Carrierˣ} (hz : z ∈ D.centerUnits)
    (x : D.Carrierˣ) : x * z = z * x := by
  obtain ⟨a, rfl⟩ := hz; exact Units.ext (Algebra.commutes _ _).symm
omit [IsTotallyReal F] in
theorem quat_diagEmb_center_comm (D : QuatAlg F) {z : D.Carrierˣ} (hz : z ∈ D.centerUnits)
    (g : D.QuatAdelic) : g * D.diagEmb z = D.diagEmb z * g := by
  obtain ⟨a, rfl⟩ := hz; apply Units.ext
  change (g : D.AdelicRing) * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
    (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * (g : D.AdelicRing)
  rw [show (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
      algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) by
    ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap], Algebra.commutes]
omit [IsTotallyReal F] in
theorem quat_centerUnitsIn_le_cosetStab {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (g : D.QuatAdelic) : D.centerUnitsIn K ≤ D.cosetStab K g := fun γ hγ ↦ by
  rw [quat_mem_cosetStab_iff, mul_assoc, ← quat_diagEmb_center_comm D hγ.1 g, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hγ.2
theorem cosetStab_image_finite_card (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g₀ : D.QuatAdelic) :
    Finite ((D.cosetStab K g₀).map (QuotientGroup.mk' (D.centerUnitsIn K))) ∧
      Nat.card ((D.cosetStab K g₀).map (QuotientGroup.mk' (D.centerUnitsIn K))) = D.stabProjCard K g₀ := by
  let Z := D.centerUnitsIn K; let Γ := D.cosetStab K g₀
  let ψ : Γ →* D.Carrierˣ ⧸ Z := (QuotientGroup.mk' Z).comp Γ.subtype
  have hψ_range : ψ.range = Γ.map (QuotientGroup.mk' Z) := by
    ext x; exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩
  have hψ_ker : ψ.ker = Z.subgroupOf Γ := by ext x; exact QuotientGroup.eq_one_iff _
  let e := (((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange ψ)).trans (MulEquiv.subgroupCongr hψ_range)).toEquiv
  have _ : Finite (Γ ⧸ Z.subgroupOf Γ) := finite_cosetStab_quot D hdef K hopen hcpt g₀
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm⟩
omit [IsTotallyReal F] in
theorem quatEllStabCard_eq_of_rel (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (δ : D.Carrierˣ) {x₁ x₂ : D.QuatAdelic} (hx : (quatEllDoubleCosetSetoid D K δ).r x₁ x₂) :
    quatEllStabCard D K δ x₁ = quatEllStabCard D K δ x₂ := by
  obtain ⟨t, u, rfl⟩ := hx; dsimp only [quatEllStabCard]
  let T := quatProjCentralizer D K δ
  let S₁ := T ⊓ (K.map (MulAut.conj x₁).toMonoidHom).comap D.diagEmb
  let S₂ := T ⊓ (K.map (MulAut.conj (D.diagEmb t.1 * x₁ * u.1)).toMonoidHom).comap D.diagEmb
  have hS (s : D.Carrierˣ) : s ∈ S₁ ↔ t.1 * s * t.1⁻¹ ∈ S₂ :=
    ⟨fun ⟨hs, ⟨k, hk, hk_eq⟩⟩ ↦ ⟨T.mul_mem (T.mul_mem t.2 hs) (T.inv_mem t.2),
      ⟨u.1⁻¹ * k * u.1, K.mul_mem (K.mul_mem (K.inv_mem u.2) hk) u.2, by
        change (D.diagEmb t.1 * x₁ * u.1) * (u.1⁻¹ * k * u.1) * (D.diagEmb t.1 * x₁ * u.1)⁻¹ =
          D.diagEmb (t.1 * s * t.1⁻¹)
        rw [map_mul, map_mul, map_inv, ← show x₁ * k * x₁⁻¹ = D.diagEmb s from hk_eq]; group⟩⟩,
    fun ⟨hs, ⟨k, hk, hk_eq⟩⟩ ↦ ⟨by simpa [mul_assoc] using T.mul_mem (T.mul_mem (T.inv_mem t.2) hs) t.2,
      ⟨u.1 * k * u.1⁻¹, K.mul_mem (K.mul_mem u.2 hk) (K.inv_mem u.2), by
        change x₁ * (u.1 * k * u.1⁻¹) * x₁⁻¹ = D.diagEmb s
        rw [show x₁ * (u.1 * k * u.1⁻¹) * x₁⁻¹ = (D.diagEmb t.1)⁻¹ *
          ((D.diagEmb t.1 * x₁ * u.1) * k * (D.diagEmb t.1 * x₁ * u.1)⁻¹) * D.diagEmb t.1 by group,
          show (D.diagEmb t.1 * x₁ * u.1) * k * (D.diagEmb t.1 * x₁ * u.1)⁻¹ =
            D.diagEmb (t.1 * s * t.1⁻¹) from hk_eq, map_mul, map_mul, map_inv]; group⟩⟩⟩
  let eS : S₁ ≃ S₂ := ⟨fun s ↦ ⟨t.1 * s.1 * t.1⁻¹, (hS s.1).mp s.2⟩,
    fun s ↦ ⟨t.1⁻¹ * s.1 * t.1, (hS (t.1⁻¹ * s.1 * t.1)).mpr (by simp [mul_assoc])⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
  refine Nat.card_congr (Quotient.congr eS fun s₁ s₂ ↦ ?_)
  simp only [QuotientGroup.leftRel_apply]
  change (s₁ : D.Carrierˣ)⁻¹ * (s₂ : D.Carrierˣ) ∈ D.centerUnitsIn K ↔
    (t.1 * s₁.1 * t.1⁻¹)⁻¹ * (t.1 * s₂.1 * t.1⁻¹) ∈ D.centerUnitsIn K
  rw [show (t.1 * s₁.1 * t.1⁻¹)⁻¹ * (t.1 * s₂.1 * t.1⁻¹) = t.1 * (s₁.1⁻¹ * s₂.1) * t.1⁻¹ by group]
  exact ⟨fun h ↦ (D.instNormal_centerUnitsIn K).conj_mem _ h t.1,
    fun h ↦ by simpa [mul_assoc] using (D.instNormal_centerUnitsIn K).conj_mem _ h t.1⁻¹⟩
omit [NumberField F] [IsTotallyReal F] in
theorem conjClasses_mk_out {M : Type*} [Monoid M] (c : ConjClasses M) : ConjClasses.mk c.out = c :=
  Quotient.out_eq c
omit [IsTotallyReal F] in
private lemma conj_quot_commutator_mem (D : QuatAlg F) (K : Subgroup D.QuatAdelic) {δ a b : D.Carrierˣ}
    (hab : (QuotientGroup.mk (a⁻¹ * δ * a) : D.Carrierˣ ⧸ D.centerUnitsIn K) = QuotientGroup.mk (b⁻¹ * δ * b)) :
    (b * a⁻¹) * δ * (b * a⁻¹)⁻¹ * δ⁻¹ ∈ D.centerUnitsIn K := by
  have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ ((D.centerUnitsIn K).inv_mem (QuotientGroup.eq.mp hab)) (δ * b)
  rwa [show (δ * b) * ((a⁻¹ * δ * a)⁻¹ * (b⁻¹ * δ * b))⁻¹ * (δ * b)⁻¹ = (b * a⁻¹) * δ * (b * a⁻¹)⁻¹ * δ⁻¹ by group] at h1
@[instance_reducible]
private def conjOrbitAction (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (g₀ : D.QuatAdelic) :
    MulAction ((D.cosetStab K g₀).map (QuotientGroup.mk' (D.centerUnitsIn K)))
      {x : D.Carrierˣ ⧸ D.centerUnitsIn K // ConjClasses.mk x = c'} where
  smul h x := ⟨h.1 * x.1 * h.1⁻¹,
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h.1⁻¹, by group⟩)).trans x.2⟩
  one_smul x := Subtype.ext (by change (1 : D.Carrierˣ ⧸ D.centerUnitsIn K) * x.1 * 1⁻¹ = x.1; simp)
  mul_smul h₁ h₂ x := Subtype.ext (by
    change (h₁.1 * h₂.1) * x.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * x.1 * h₂.1⁻¹) * h₁.1⁻¹; group)
omit [IsTotallyReal F] in
private lemma quatOrbital_stab_card_eq (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (g₀ : D.QuatAdelic)
    {x₀ : {x : D.Carrierˣ ⧸ D.centerUnitsIn K // ConjClasses.mk x = c'}}
    {γ₀ : D.Carrierˣ} (hγ₀ : QuotientGroup.mk (γ₀⁻¹ * c'.out.out * γ₀) = x₀.1) :
    letI := conjOrbitAction D K c' g₀
    Nat.card (MulAction.stabilizer ((D.cosetStab K g₀).map (QuotientGroup.mk' (D.centerUnitsIn K))) x₀) =
      quatEllStabCard D K c'.out.out (D.diagEmb γ₀ * g₀) := by
  let _ := conjOrbitAction D K c' g₀
  let δ := c'.out.out; let Z := D.centerUnitsIn K; let G := D.Carrierˣ ⧸ Z
  let H := (D.cosetStab K g₀).map (QuotientGroup.mk' Z)
  let S_p := quatProjCentralizer D K δ ⊓ D.cosetStab K (D.diagEmb γ₀ * g₀)
  let ψ_S : S_p →* MulAction.stabilizer H x₀ :=
    { toFun s' := ⟨⟨QuotientGroup.mk (γ₀⁻¹ * s'.1 * γ₀), Subgroup.mem_map_of_mem _ (quat_mem_cosetStab_iff.mpr <| by
        rw [show g₀⁻¹ * D.diagEmb (γ₀⁻¹ * s'.1 * γ₀) * g₀ = (D.diagEmb γ₀ * g₀)⁻¹ * D.diagEmb s'.1 * (D.diagEmb γ₀ * g₀) by
          rw [map_mul, map_mul, map_inv]; group]; exact quat_mem_cosetStab_iff.mp s'.2.2)⟩, Subtype.ext <| by
        change QuotientGroup.mk (γ₀⁻¹ * s'.1 * γ₀) * x₀.1 * (QuotientGroup.mk (γ₀⁻¹ * s'.1 * γ₀))⁻¹ = x₀.1
        rw [← hγ₀, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
          show (γ₀⁻¹ * s'.1 * γ₀) * (γ₀⁻¹ * δ * γ₀) * (γ₀⁻¹ * s'.1 * γ₀)⁻¹ = γ₀⁻¹ * (s'.1 * δ * s'.1⁻¹) * γ₀ by group]
        apply QuotientGroup.eq.mpr
        have hconj := (D.instNormal_centerUnitsIn K).conj_mem _ (Z.inv_mem s'.2.1) (γ₀⁻¹ * δ⁻¹)
        rwa [show (γ₀⁻¹ * δ⁻¹) * (s'.1 * δ * s'.1⁻¹ * δ⁻¹)⁻¹ * (γ₀⁻¹ * δ⁻¹)⁻¹ =
          (γ₀⁻¹ * (s'.1 * δ * s'.1⁻¹) * γ₀)⁻¹ * (γ₀⁻¹ * δ * γ₀) by group] at hconj⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' _ _ := Subtype.ext (Subtype.ext (by simp [← QuotientGroup.mk_mul]; congr 1; group)) }
  have hψS_ker : ψ_S.ker = Z.subgroupOf S_p := by
    ext s'; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, ψ_S,
      MonoidHom.coe_mk, OneHom.coe_mk, OneMemClass.coe_one, QuotientGroup.eq_one_iff]
    exact ⟨fun h ↦ by simpa [mul_assoc] using (D.instNormal_centerUnitsIn K).conj_mem _ h γ₀,
      fun h ↦ (D.instNormal_centerUnitsIn K).conj_mem _ h γ₀⁻¹⟩
  have hψS_surj : Function.Surjective ψ_S := fun ⟨h, hh⟩ ↦ by
    obtain ⟨s, hs, hs_eq⟩ := h.2
    have hstab : (QuotientGroup.mk (s * (γ₀⁻¹ * δ * γ₀) * s⁻¹) : G) = QuotientGroup.mk (γ₀⁻¹ * δ * γ₀) := by
      have hval := congrArg Subtype.val hh; change h.1 * x₀.1 * h.1⁻¹ = x₀.1 at hval
      rwa [← hs_eq, ← hγ₀, QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hval
    have hs' : γ₀ * s * γ₀⁻¹ ∈ S_p := ⟨by
      have hcomm := conj_quot_commutator_mem D K (δ := δ) (a := γ₀ * s⁻¹) (b := γ₀) (by simpa [mul_assoc] using hstab)
      show (γ₀ * s * γ₀⁻¹) * δ * (γ₀ * s * γ₀⁻¹)⁻¹ * δ⁻¹ ∈ Z; simpa [mul_assoc] using hcomm,
      quat_mem_cosetStab_iff.mpr <| by
        rw [show (D.diagEmb γ₀ * g₀)⁻¹ * D.diagEmb (γ₀ * s * γ₀⁻¹) * (D.diagEmb γ₀ * g₀) = g₀⁻¹ * D.diagEmb s * g₀ by
          rw [map_mul, map_mul, map_inv]; group]; exact quat_mem_cosetStab_iff.mp hs⟩
    exact ⟨⟨γ₀ * s * γ₀⁻¹, hs'⟩, Subtype.ext (Subtype.ext (by
      change QuotientGroup.mk (γ₀⁻¹ * (γ₀ * s * γ₀⁻¹) * γ₀) = h.1; simpa [mul_assoc] using hs_eq))⟩
  exact (Nat.card_congr (((QuotientGroup.quotientMulEquivOfEq hψS_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ_S hψS_surj)).toEquiv)).symm
omit [IsTotallyReal F] in
private lemma phi_eq_of_quatEll_rel (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) {δ γ : D.Carrierˣ} {g₀ y : D.QuatAdelic}
    (hy : (quatEllDoubleCosetSetoid D K δ).r (D.diagEmb γ * g₀) y)
    {x : D.Carrierˣ ⧸ D.centerUnitsIn K} (hx : QuotientGroup.mk (γ⁻¹ * δ * γ) = x) :
    φ (g₀⁻¹ * D.diagEmb x.out * g₀) = φ (y⁻¹ * D.diagEmb δ * y) := by
  let Z := D.centerUnitsIn K; obtain ⟨z₀, hz₀⟩ := QuotientGroup.mk_out_eq_mul Z (γ⁻¹ * δ * γ)
  have hL : φ (g₀⁻¹ * D.diagEmb x.out * g₀) = φ (g₀⁻¹ * D.diagEmb (γ⁻¹ * δ * γ) * g₀) := by
    rw [show x.out = (γ⁻¹ * δ * γ) * z₀.1 by rw [← hx]; exact hz₀, map_mul,
      show g₀⁻¹ * (D.diagEmb (γ⁻¹ * δ * γ) * D.diagEmb z₀.1) * g₀ =
        (g₀⁻¹ * D.diagEmb (γ⁻¹ * δ * γ)) * (D.diagEmb z₀.1 * g₀) by group,
      ← quat_diagEmb_center_comm D z₀.2.1 g₀, ← mul_assoc, hφ.2.1 _ z₀.2.2]
  obtain ⟨t, u, rfl⟩ := hy; let z : D.Carrierˣ := t.1⁻¹ * δ * t.1 * δ⁻¹
  have hz : z ∈ Z := (quatProjCentralizer D K δ).inv_mem t.2
  have htz : t.1⁻¹ * δ * t.1 = δ * z := (show t.1⁻¹ * δ * t.1 = z * δ by simp [z]).trans (quat_center_comm D hz.1 δ).symm
  have heq1 : (D.diagEmb t.1 * (D.diagEmb γ * g₀) * u.1)⁻¹ * D.diagEmb δ * (D.diagEmb t.1 * (D.diagEmb γ * g₀) * u.1) =
      u.1⁻¹ * ((g₀⁻¹ * D.diagEmb γ⁻¹ * D.diagEmb (t.1⁻¹ * δ * t.1) * D.diagEmb γ * g₀) * u.1) := by
    rw [map_mul, map_mul, map_inv, map_inv]; group
  have heq2 : g₀⁻¹ * D.diagEmb γ⁻¹ * (D.diagEmb δ * D.diagEmb z) * D.diagEmb γ * g₀ =
      (g₀⁻¹ * D.diagEmb (γ⁻¹ * δ * γ) * g₀) * D.diagEmb z := by
    rw [show g₀⁻¹ * D.diagEmb γ⁻¹ * (D.diagEmb δ * D.diagEmb z) * D.diagEmb γ * g₀ =
      (g₀⁻¹ * D.diagEmb γ⁻¹ * D.diagEmb δ) * (D.diagEmb z * D.diagEmb γ) * g₀ by group,
      ← quat_diagEmb_center_comm D hz.1 (D.diagEmb γ),
      show (g₀⁻¹ * D.diagEmb γ⁻¹ * D.diagEmb δ) * (D.diagEmb γ * D.diagEmb z) * g₀ =
      (g₀⁻¹ * D.diagEmb γ⁻¹ * D.diagEmb δ * D.diagEmb γ) * (D.diagEmb z * g₀) by group,
      ← quat_diagEmb_center_comm D hz.1 g₀, map_mul D.diagEmb (γ⁻¹ * δ) γ, map_mul D.diagEmb γ⁻¹ δ, map_inv]; group
  rw [hL, heq1, hφ.1 _ (K.inv_mem u.2), hφ.2.1 _ u.2, htz, map_mul D.diagEmb δ z, heq2, hφ.2.1 _ hz.2]
omit [IsTotallyReal F] in
private lemma hex_conj_rep (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K))
    (x : {x : D.Carrierˣ ⧸ D.centerUnitsIn K // ConjClasses.mk x = c'}) :
    ∃ γ : D.Carrierˣ, QuotientGroup.mk (γ⁻¹ * c'.out.out * γ) = x.1 := by
  have hx' : ConjClasses.mk x.1 = ConjClasses.mk (QuotientGroup.mk c'.out.out : D.Carrierˣ ⧸ D.centerUnitsIn K) := by
    rw [x.2, QuotientGroup.out_eq', conjClasses_mk_out]
  obtain ⟨gq, hgq⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx'.symm)
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective gq⁻¹
  exact ⟨γ, by rw [← hgq, ← inv_inv gq, ← hγ, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_inv]⟩
private def quatMapP (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (q : QuatDoubleCoset D K)
    (x : {x : D.Carrierˣ ⧸ D.centerUnitsIn K // ConjClasses.mk x = c'}) :
    {p : Quotient (quatEllDoubleCosetSetoid D K c'.out.out) // Quotient.mk (quatDoubleCosetSetoid D K) p.out = q} :=
  let γ := (hex_conj_rep D K c' x).choose
  ⟨Quotient.mk (quatEllDoubleCosetSetoid D K c'.out.out) (D.diagEmb γ * q.out), by
    obtain ⟨t, u, hu⟩ := Quotient.exact (Quotient.out_eq
      (Quotient.mk (quatEllDoubleCosetSetoid D K c'.out.out) (D.diagEmb γ * q.out))).symm
    have hmk : Quotient.mk (quatDoubleCosetSetoid D K) (D.diagEmb γ * q.out) = q :=
      (Quotient.sound (s := quatDoubleCosetSetoid D K) ⟨γ, 1, by simp⟩).symm.trans (Quotient.out_eq q)
    exact (Quotient.sound (s := quatDoubleCosetSetoid D K) ⟨t.1, u, hu⟩).symm.trans hmk⟩
omit [IsTotallyReal F] in
private lemma quatMapP_mk (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (q : QuatDoubleCoset D K)
    {x : {x : D.Carrierˣ ⧸ D.centerUnitsIn K // ConjClasses.mk x = c'}} {γ : D.Carrierˣ}
    (hγ : QuotientGroup.mk (γ⁻¹ * c'.out.out * γ) = x.1) :
    (quatMapP D K c' q x).1 = Quotient.mk (quatEllDoubleCosetSetoid D K c'.out.out) (D.diagEmb γ * q.out) :=
  Quotient.sound ⟨⟨γ * (hex_conj_rep D K c' x).choose⁻¹,
    conj_quot_commutator_mem D K ((hex_conj_rep D K c' x).choose_spec.trans hγ.symm)⟩, 1,
    by simp [map_mul, map_inv, mul_assoc]⟩
omit [IsTotallyReal F] in
private lemma quatMapP_eq_iff (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (q : QuatDoubleCoset D K)
    (x₁ x₂ : {x : D.Carrierˣ ⧸ D.centerUnitsIn K // ConjClasses.mk x = c'}) :
    letI := conjOrbitAction D K c' q.out
    quatMapP D K c' q x₁ = quatMapP D K c' q x₂ ↔
      x₂ ∈ MulAction.orbit ((D.cosetStab K q.out).map (QuotientGroup.mk' (D.centerUnitsIn K))) x₁ := by
  let _ := conjOrbitAction D K c' q.out
  let δ := c'.out.out; let Z := D.centerUnitsIn K; let g₀ := q.out; let Γ := D.cosetStab K g₀
  constructor
  · intro heq; obtain ⟨t, u, hu⟩ := Quotient.exact (congrArg Subtype.val heq)
    let γ₁ := (hex_conj_rep D K c' x₁).choose; let γ₂ := (hex_conj_rep D K c' x₂).choose; let s := γ₁⁻¹ * t.1⁻¹ * γ₂
    have hs : s ∈ Γ := quat_mem_cosetStab_iff.mpr <| by
      rw [show g₀⁻¹ * D.diagEmb s * g₀ = u.1 by
        calc g₀⁻¹ * D.diagEmb (γ₁⁻¹ * t.1⁻¹ * γ₂) * g₀ = (D.diagEmb t.1 * (D.diagEmb γ₁ * g₀))⁻¹ *
            (D.diagEmb γ₂ * g₀) := by rw [map_mul, map_mul, map_inv, map_inv]; group
          _ = u.1 := by dsimp only [g₀, γ₁, γ₂]; rw [hu]; group]; exact u.2
    refine ⟨⟨QuotientGroup.mk s⁻¹, Subgroup.mem_map_of_mem _ (Γ.inv_mem hs)⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk s⁻¹ * x₁.1 * (QuotientGroup.mk s⁻¹)⁻¹ = x₂.1
    rw [← (hex_conj_rep D K c' x₁).choose_spec, ← (hex_conj_rep D K c' x₂).choose_spec,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, inv_inv,
      show s⁻¹ * (γ₁⁻¹ * δ * γ₁) * s = γ₂⁻¹ * (t.1 * δ * t.1⁻¹) * γ₂ by dsimp [s]; group]
    apply QuotientGroup.eq.mpr
    have hconj := (D.instNormal_centerUnitsIn K).conj_mem _ (Z.inv_mem t.2) (γ₂⁻¹ * δ⁻¹)
    rwa [show (γ₂⁻¹ * δ⁻¹) * (t.1 * δ * t.1⁻¹ * δ⁻¹)⁻¹ * (γ₂⁻¹ * δ⁻¹)⁻¹ =
      (γ₂⁻¹ * (t.1 * δ * t.1⁻¹) * γ₂)⁻¹ * (γ₂⁻¹ * δ * γ₂) by group] at hconj
  · rintro ⟨h, rfl⟩; obtain ⟨s, hs, hs_eq⟩ := h.2; let γ₁ := (hex_conj_rep D K c' x₁).choose
    have hγ₂ : QuotientGroup.mk ((γ₁ * s⁻¹)⁻¹ * δ * (γ₁ * s⁻¹)) = (h • x₁).1 := by
      change _ = h.1 * x₁.1 * h.1⁻¹; rw [← hs_eq, ← (hex_conj_rep D K c' x₁).choose_spec]
      simp only [QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      congr 1; dsimp only [γ₁, δ]; group
    apply Subtype.ext; rw [quatMapP_mk D K c' q hγ₂]
    refine Quotient.sound (s := quatEllDoubleCosetSetoid D K δ)
      ⟨1, ⟨g₀⁻¹ * D.diagEmb s⁻¹ * g₀, quat_mem_cosetStab_iff.mp (Γ.inv_mem hs)⟩, ?_⟩
    change D.diagEmb (γ₁ * s⁻¹) * g₀ = D.diagEmb 1 * (D.diagEmb γ₁ * g₀) * (g₀⁻¹ * D.diagEmb s⁻¹ * g₀)
    rw [map_mul, map_one, one_mul]; group
theorem quatOrbital_per_class_per_doubleCoset (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (k : ℕ) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : ∀ γ ∈ D.centerUnitsIn K, D.weightRep (QuatWeight.parallel k) γ = 1)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (T_all : Finset (D.Carrierˣ ⧸ D.centerUnitsIn K))
    (hT_all : ∀ (q : QuatDoubleCoset D K) (x : D.Carrierˣ ⧸ D.centerUnitsIn K),
      x ∉ T_all → φ (q.out⁻¹ * D.diagEmb x.out * q.out) = 0)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (q : QuatDoubleCoset D K) :
    let δ := c'.out.out
    let V_q := {p : Quotient (quatEllDoubleCosetSetoid D K δ) // Quotient.mk (quatDoubleCosetSetoid D K) p.out = q}
    Summable (fun p : V_q ↦ ((quatEllStabCard D K δ p.1.out : ℂ)⁻¹) * φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out)) ∧
    (D.stabProjCard K q.out : ℂ)⁻¹ *
      ∑ x ∈ T_all with ConjClasses.mk x = c',
        φ (q.out⁻¹ * D.diagEmb x.out * q.out) * LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) =
      LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ) *
        ∑' p : V_q, ((quatEllStabCard D K δ p.1.out : ℂ)⁻¹) * φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out) := by
  intro δ V_q
  let Z := D.centerUnitsIn K; let g₀ := q.out; let G := D.Carrierˣ ⧸ Z
  let H := (D.cosetStab K g₀).map (QuotientGroup.mk' Z)
  obtain ⟨_, hcard_H⟩ := cosetStab_image_finite_card D hdef K hopen hcpt g₀
  have hcard_H_pos : 0 < D.stabProjCard K g₀ := hcard_H ▸ Nat.card_pos
  let X := {x : G // ConjClasses.mk x = c'}; let _ : MulAction H X := conjOrbitAction D K c' g₀
  let map_p : X → V_q := quatMapP D K c' q
  have hphi_map_p (x : X) :
      φ (g₀⁻¹ * D.diagEmb x.1.out * g₀) = φ ((map_p x).1.out⁻¹ * D.diagEmb δ * (map_p x).1.out) :=
    phi_eq_of_quatEll_rel D K hφ (Quotient.exact (Quotient.out_eq (map_p x).1).symm) (hex_conj_rep D K c' x).choose_spec
  have htr_eq (x : X) :
      LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.1.out) =
        LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ) := by
    let γ := (hex_conj_rep D K c' x).choose; obtain ⟨z₀, hz₀⟩ := QuotientGroup.mk_out_eq_mul Z (γ⁻¹ * δ * γ)
    rw [show x.1.out = (γ⁻¹ * δ * γ) * z₀.1 by rw [← (hex_conj_rep D K c' x).choose_spec]; exact hz₀,
      map_mul (D.weightRep _), hZ z₀.1 z₀.2, mul_one, map_mul (D.weightRep _),
      LinearMap.trace_mul_comm, ← map_mul (D.weightRep _), show γ * (γ⁻¹ * δ) = δ by group]
  let S_c : Finset X := (T_all.filter (fun x ↦ ConjClasses.mk x = c')).subtype (fun x ↦ ConjClasses.mk x = c')
  let P_fin : Finset V_q := S_c.image map_p
  have hsupp_V : ∀ p ∉ P_fin, ((quatEllStabCard D K δ p.1.out : ℂ)⁻¹) *
      φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out) = 0 := fun p hp ↦ by
    by_contra hne; have hphi_p : φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out) ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨γ, u, hu⟩ := Quotient.exact ((Quotient.out_eq q).trans p.2.symm)
    have hx_conj : ConjClasses.mk (QuotientGroup.mk (γ⁻¹ * δ * γ) : G) = c' := by
      have h1 : ConjClasses.mk (QuotientGroup.mk (γ⁻¹ * δ * γ) : G) = ConjClasses.mk (QuotientGroup.mk δ : G) :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨QuotientGroup.mk γ, by
          simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]; congr 1; group⟩)
      rw [h1, QuotientGroup.out_eq', conjClasses_mk_out]
    let x : X := ⟨QuotientGroup.mk (γ⁻¹ * δ * γ), hx_conj⟩
    have hmap_eq : map_p x = p := Subtype.ext <| by
      rw [quatMapP_mk D K c' q (γ := γ) rfl]
      exact (Quotient.sound (s := quatEllDoubleCosetSetoid D K δ) ⟨1, u, by simpa using hu⟩).trans (Quotient.out_eq p.1)
    have hx_T : x.1 ∈ T_all := by
      by_contra hnot; have h0 := hT_all q x.1 hnot; rw [hphi_map_p x, hmap_eq] at h0; exact hphi_p h0
    exact hp (Finset.mem_image.mpr ⟨x, Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hx_T, x.2⟩), hmap_eq⟩)
  refine ⟨summable_of_ne_finset_zero hsupp_V, ?_⟩
  rw [tsum_eq_sum hsupp_V,
    show (D.stabProjCard K q.out : ℂ)⁻¹ *
      ∑ x ∈ T_all with ConjClasses.mk x = c',
        φ (q.out⁻¹ * D.diagEmb x.out * q.out) * LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) =
      (D.stabProjCard K g₀ : ℂ)⁻¹ *
        ∑ x ∈ S_c, φ (g₀⁻¹ * D.diagEmb x.1.out * g₀) * LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.1.out)
    from congrArg _ (Finset.sum_nbij (s := S_c) (t := T_all.filter (fun x ↦ ConjClasses.mk x = c'))
      (fun x : X ↦ x.1) (fun x hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_subtype.mpr hx, rfl⟩) (fun _ _ ↦ rfl)).symm,
    ← Finset.sum_fiberwise_of_maps_to (s := S_c) (t := P_fin) (g := map_p)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx) _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hphi0 : φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out) = 0
  · simp only [hphi0, mul_zero]
    rw [Finset.sum_eq_zero fun x hx ↦ by rw [hphi_map_p x, (Finset.mem_filter.mp hx).2, hphi0, zero_mul], mul_zero]
  · obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hp
    have hx₀_orb : (S_c.filter (fun x ↦ map_p x = p) : Set X) = MulAction.orbit H x₀ := by
      ext x; have hiff := quatMapP_eq_iff D K c' q x₀ x; rw [Finset.mem_coe, Finset.mem_filter, ← hx₀]
      refine ⟨fun h ↦ hiff.mp h.2.symm, fun h ↦ ⟨Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨?_, x.2⟩), (hiff.mpr h).symm⟩⟩
      by_contra hnot; have h0 := hT_all q x.1 hnot
      rw [hphi_map_p x, show map_p x = p from (hiff.mpr h).symm.trans hx₀] at h0; exact hphi0 h0
    have hstab_eq : Nat.card (MulAction.stabilizer H x₀) = quatEllStabCard D K δ p.1.out := by
      rw [← hx₀, ← quatEllStabCard_eq_of_rel D K δ (Quotient.exact (Quotient.out_eq (map_p x₀).1).symm)]
      exact quatOrbital_stab_card_eq D K c' g₀ (hex_conj_rep D K c' x₀).choose_spec
    have hmul_card : (S_c.filter (fun x ↦ map_p x = p)).card * quatEllStabCard D K δ p.1.out = D.stabProjCard K g₀ := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, hx₀_orb, ← hstab_eq, ← hcard_H,
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x₀), ← Subgroup.index_eq_card]
      exact Subgroup.index_mul_card (MulAction.stabilizer H x₀)
    have hcard_p_pos : 0 < quatEllStabCard D K δ p.1.out :=
      Nat.pos_of_ne_zero fun h0 ↦ hcard_H_pos.ne' (by simpa [h0] using hmul_card.symm)
    have hsum_fiber : ∑ x ∈ S_c.filter (fun x ↦ map_p x = p),
        φ (g₀⁻¹ * D.diagEmb x.1.out * g₀) * LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.1.out) =
        ((S_c.filter (fun x ↦ map_p x = p)).card : ℂ) *
          (φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out) * LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hphi_map_p x, (Finset.mem_filter.mp hx).2, htr_eq x]
    have hdiv : (D.stabProjCard K g₀ : ℂ)⁻¹ * ((S_c.filter (fun x ↦ map_p x = p)).card : ℂ) =
        (quatEllStabCard D K δ p.1.out : ℂ)⁻¹ :=
      (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hcard_H_pos.ne')).mpr <|
        (eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hcard_p_pos.ne')).mpr (by exact_mod_cast hmul_card)
    rw [hsum_fiber, ← mul_assoc, hdiv]; ring
end Lib.HilbertGalois
