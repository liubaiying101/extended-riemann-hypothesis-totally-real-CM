module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.OrbitalConjugacy
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Projective centralizers and finite-adelic orbital matching for definite `Dˣ` vs `GL₂`

Round-4 skeleton split from `EllipticOrbitalUnfolding.lean`:
* Projective centralizer `quatProjCentralizer`, double-coset setoid `quatEllDoubleCosetSetoid`,
  and stabilizer cardinality `quatEllStabCard` on definite `D`.
* `finite_adelic_orbital_eq_of_matching`: matches the finite-adelic orbital sums of matching
  elliptic `(δ, γ)` using the `[T^{proj} : T] ∈ {1, 2}` unfolding to `T = F(γ)ˣ ≅ F(δ)ˣ`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective centralizer `{t ∈ Dˣ | t δ t⁻¹ δ⁻¹ ∈ Z_K}` in `Dˣ(F)`. -/
def quatProjCentralizer (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) :
    Subgroup D.Carrierˣ where
  carrier := {t | t * δ * t⁻¹ * δ⁻¹ ∈ D.centerUnitsIn K}
  one_mem' := by simp
  mul_mem' {t₁ t₂} h₁ h₂ := by
    show (t₁ * t₂) * δ * (t₁ * t₂)⁻¹ * δ⁻¹ ∈ D.centerUnitsIn K
    have heq : (t₁ * t₂) * δ * (t₁ * t₂)⁻¹ * δ⁻¹ =
        (t₁ * (t₂ * δ * t₂⁻¹ * δ⁻¹) * t₁⁻¹) * (t₁ * δ * t₁⁻¹ * δ⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ ((D.instNormal_centerUnitsIn K).conj_mem _ h₂ t₁) h₁
  inv_mem' {t} ht := by
    show t⁻¹ * δ * t⁻¹⁻¹ * δ⁻¹ ∈ D.centerUnitsIn K
    have heq : t⁻¹ * δ * t⁻¹⁻¹ * δ⁻¹ = (t⁻¹ * (t * δ * t⁻¹ * δ⁻¹) * t⁻¹⁻¹)⁻¹ := by group
    rw [heq]
    exact Subgroup.inv_mem _ ((D.instNormal_centerUnitsIn K).conj_mem _ ht t⁻¹)

/-- Setoid for `T_δ^{proj} \ Dˣ(𝔸_F^f) / K` and projective stabilizer cardinality. -/
def quatEllDoubleCosetSetoid (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) :
    Setoid D.QuatAdelic where
  r g₁ g₂ := ∃ (t : quatProjCentralizer D K δ) (u : K), g₂ = D.diagEmb t.1 * g₁ * u.1
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦
       ⟨t₂ * t₁, u₁ * u₂, by rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

def quatEllStabCard (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ)
    (g : D.QuatAdelic) : ℕ :=
  let S : Subgroup D.Carrierˣ :=
    quatProjCentralizer D K δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb
  Nat.card (S ⧸ (D.centerUnitsIn K).subgroupOf S)

private def genDoubleCoset {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (Q : Subgroup H) : Setoid A where
  r g₁ g₂ := ∃ (t : Q) (u : K), g₂ = ι t.1 * g₁ * u.1
  iseqv := ⟨fun g ↦ ⟨1, 1, by simp⟩, fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩, fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦ ⟨t₂ * t₁, u₁ * u₂, by rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

private def genStabCard {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (Z Q : Subgroup H) (g : A) : ℕ :=
  let S : Subgroup H := Q ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι; Nat.card (S ⧸ Z.subgroupOf S)

omit [IsTotallyReal F] in
private lemma genStabCard_eq_of_equiv {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (Z Q : Subgroup H) (hZ_conj : ∀ q ∈ Q, ∀ z ∈ Z, q * z * q⁻¹ ∈ Z) {g₁ g₂ : A} (h : (genDoubleCoset ι K Q).r g₁ g₂) : genStabCard ι K Z Q g₁ = genStabCard ι K Z Q g₂ := by
  obtain ⟨t, u, hg⟩ := h; let S₁ := Q ⊓ (K.map (MulAut.conj g₁).toMonoidHom).comap ι; let S₂ := Q ⊓ (K.map (MulAut.conj g₂).toMonoidHom).comap ι
  have hmem {s : H} : s ∈ S₂ ↔ t.1⁻¹ * s * t.1 ∈ S₁ := by
    simp only [S₁, S₂, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine and_congr ⟨fun hs ↦ Q.mul_mem (Q.mul_mem (Q.inv_mem t.2) hs) t.2, fun hs ↦ by simpa [mul_assoc] using Q.mul_mem (Q.mul_mem t.2 hs) (Q.inv_mem t.2)⟩
      ⟨fun ⟨k, hk, hks⟩ ↦ ⟨u.1 * k * u.1⁻¹, K.mul_mem (K.mul_mem u.2 hk) (K.inv_mem u.2), by rw [map_mul, map_mul, map_inv, ← hks, hg]; group⟩,
       fun ⟨k, hk, hks⟩ ↦ ⟨u.1⁻¹ * k * u.1, K.mul_mem (K.mul_mem (K.inv_mem u.2) hk) u.2, by rw [hg, show ι s = ι t.1 * (g₁ * k * g₁⁻¹) * (ι t.1)⁻¹ from by rw [hks, map_mul, map_mul, map_inv]; group]; group⟩⟩
  let toFun : S₂ → S₁ := fun s ↦ ⟨t.1⁻¹ * s.1 * t.1, hmem.mp s.2⟩; let invFun : S₁ → S₂ := fun s ↦ ⟨t.1 * s.1 * t.1⁻¹, hmem.mpr (by simp [mul_assoc])⟩
  exact (Nat.card_congr (α := S₂ ⧸ Z.subgroupOf S₂) (β := S₁ ⧸ Z.subgroupOf S₁)
    { toFun := Quotient.map' toFun fun s₁ s₂ hs ↦ QuotientGroup.leftRel_apply.mpr (by have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S₂ := QuotientGroup.leftRel_apply.mp hs; simpa [Subgroup.mem_subgroupOf, toFun, mul_assoc] using hZ_conj t.1⁻¹ (Q.inv_mem t.2) _ hs'), invFun := Quotient.map' invFun fun s₁ s₂ hs ↦ QuotientGroup.leftRel_apply.mpr (by have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S₁ := QuotientGroup.leftRel_apply.mp hs; simpa [Subgroup.mem_subgroupOf, invFun, mul_assoc] using hZ_conj t.1 t.2 _ hs'), left_inv q := by induction q using Quotient.inductionOn' with | h s => exact congrArg QuotientGroup.mk (Subtype.ext (by simp [toFun, invFun, mul_assoc])), right_inv q := by induction q using Quotient.inductionOn' with | h s => exact congrArg QuotientGroup.mk (Subtype.ext (by simp [toFun, invFun, mul_assoc])) }).symm

omit [IsTotallyReal F] in
private lemma proj_doubleCoset_finite_iff {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (P T : Subgroup H) (hTP : T ≤ P) (hfin_PT : Finite (P ⧸ T.subgroupOf P)) (f : A → ℂ) (hf_inv : ∀ g₁ g₂, (genDoubleCoset ι K P).r g₁ g₂ → f g₁ = f g₂) : Set.Finite {q : Quotient (genDoubleCoset ι K P) | f q.out ≠ 0} ↔ Set.Finite {r : Quotient (genDoubleCoset ι K T) | f r.out ≠ 0} := by
  let π : Quotient (genDoubleCoset ι K T) → Quotient (genDoubleCoset ι K P) := Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨⟨t.1, hTP t.2⟩, u, h⟩
  have hπ_mk (r) : π r = Quotient.mk (genDoubleCoset ι K P) r.out := congrArg π (Quotient.out_eq r).symm
  have hπ_val (r) : f r.out = f (π r).out := hf_inv _ _ (Quotient.exact ((hπ_mk r).symm.trans (Quotient.out_eq (π r)).symm))
  have hfib (q) : Set.Finite {r | π r = q} := by
    refine (Set.finite_range fun c : P ⧸ T.subgroupOf P ↦ Quotient.mk (genDoubleCoset ι K T) (ι (c.out⁻¹ : P).1 * q.out)).subset fun r hr ↦ ?_; obtain ⟨p, u, hp⟩ := Quotient.exact ((Quotient.out_eq q).trans (hr.symm.trans (hπ_mk r))); let c : P ⧸ T.subgroupOf P := QuotientGroup.mk p⁻¹
    have hmem : p * c.out ∈ T.subgroupOf P := by simpa [mul_assoc] using QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
    exact ⟨c, (Quotient.sound (s := genDoubleCoset ι K T) ⟨⟨(p * c.out).1⁻¹, T.inv_mem hmem⟩, u⁻¹, by dsimp; rw [hp]; simp only [map_mul, map_inv, mul_assoc]; group⟩).symm.trans (Quotient.out_eq r)⟩
  refine ⟨fun hP ↦ (show {r | f r.out ≠ 0} = ⋃ q ∈ {q | f q.out ≠ 0}, {r | π r = q} from by ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]; exact ⟨fun hr ↦ ⟨π r, hπ_val r ▸ hr, rfl⟩, fun ⟨q, hq, hr⟩ ↦ by rwa [hπ_val, hr]⟩) ▸ hP.biUnion fun q _ ↦ hfib q, fun hT ↦ (hT.image π).subset fun q hq ↦ ⟨Quotient.mk _ q.out, by change f (Quotient.mk (genDoubleCoset ι K T) q.out).out ≠ 0; rwa [hπ_val, show π (Quotient.mk (genDoubleCoset ι K T) q.out) = q from Quotient.out_eq q], Quotient.out_eq q⟩⟩

omit [IsTotallyReal F] in
private lemma unfold_proj_orbital_sum {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A) (Z P T : Subgroup H) (hZT : Z ≤ T) (hTP : T ≤ P) (hZ_conj : ∀ p ∈ P, ∀ z ∈ Z, p * z * p⁻¹ ∈ Z) (hfin_PT : Finite (P ⧸ T.subgroupOf P)) (hfin_T : ∀ g : A, Finite (↥(T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι) ⧸ Z.subgroupOf (T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι))) (f : A → ℂ) (hf_inv : ∀ g₁ g₂, (genDoubleCoset ι K P).r g₁ g₂ → f g₁ = f g₂) (hsupp : Set.Finite {q : Quotient (genDoubleCoset ι K P) | f q.out ≠ 0}) :
    (Nat.card (P ⧸ T.subgroupOf P) : ℂ) * ∑' q : Quotient (genDoubleCoset ι K P), (genStabCard ι K Z P q.out : ℂ)⁻¹ * f q.out = ∑' r : Quotient (genDoubleCoset ι K T), (genStabCard ι K Z T r.out : ℂ)⁻¹ * f r.out := by
  classical
  have hsupp_T := (proj_doubleCoset_finite_iff ι K P T hTP hfin_PT f hf_inv).mp hsupp; let π : Quotient (genDoubleCoset ι K T) → Quotient (genDoubleCoset ι K P) := Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨⟨t.1, hTP t.2⟩, u, h⟩
  have hπ_mk (r) : π r = Quotient.mk (genDoubleCoset ι K P) r.out := congrArg π (Quotient.out_eq r).symm; have hπ_val (r) : f r.out = f (π r).out := hf_inv _ _ (Quotient.exact ((hπ_mk r).symm.trans (Quotient.out_eq (π r)).symm))
  have hfib_sum (q) (hq : q ∈ hsupp.toFinset) : ∑ r ∈ hsupp_T.toFinset with π r = q, (genStabCard ι K Z T r.out : ℂ)⁻¹ * f r.out = (Nat.card (P ⧸ T.subgroupOf P) : ℂ) * ((genStabCard ι K Z P q.out : ℂ)⁻¹ * f q.out) := by
    let x := q.out; let S_P := P ⊓ (K.map (MulAut.conj x).toMonoidHom).comap ι; let S_T := T ⊓ (K.map (MulAut.conj x).toMonoidHom).comap ι
    have : (Z.subgroupOf S_P).Normal := ⟨fun {n} hn g ↦ hZ_conj g.1 g.2.1 n.1 hn⟩; let G_x := S_P ⧸ Z.subgroupOf S_P; let X := P ⧸ T.subgroupOf P
    have hfin_Gx : Finite G_x := by
      let i_SP : S_P →* P := Subgroup.inclusion inf_le_left
      have hfin1 : Finite (S_P ⧸ S_T.subgroupOf S_P) := Finite.of_injective (Quotient.map' i_SP fun a b h ↦ QuotientGroup.leftRel_apply.mpr (by have h' : a⁻¹ * b ∈ S_T.subgroupOf S_P := QuotientGroup.leftRel_apply.mp h; change (i_SP a)⁻¹ * i_SP b ∈ T.subgroupOf P; exact h'.1)) fun a b h ↦ by induction a using Quotient.inductionOn' with | h s₁ => induction b using Quotient.inductionOn' with | h s₂ =>
        have h1 := QuotientGroup.eq.mp (show (QuotientGroup.mk (i_SP s₁) : X) = QuotientGroup.mk (i_SP s₂) from h); exact QuotientGroup.eq.mpr ⟨h1, (S_P.mul_mem (S_P.inv_mem s₁.2) s₂.2).2⟩
      have _ := hfin_T x; let toB : G_x → S_P ⧸ S_T.subgroupOf S_P := Quotient.map' id fun a b h ↦ QuotientGroup.leftRel_apply.mpr (by have h' : a⁻¹ * b ∈ Z.subgroupOf S_P := QuotientGroup.leftRel_apply.mp h; exact ⟨hZT h', (a⁻¹ * b).2.2⟩)
      let f_inj : G_x → (S_P ⧸ S_T.subgroupOf S_P) × (S_T ⧸ Z.subgroupOf S_T) := fun g ↦ let qB := toB g; let hd : qB.out⁻¹ * g.out ∈ S_T.subgroupOf S_P := QuotientGroup.eq.mp (show (QuotientGroup.mk qB.out : S_P ⧸ S_T.subgroupOf S_P) = QuotientGroup.mk g.out from (QuotientGroup.out_eq' qB).trans (congrArg toB (QuotientGroup.out_eq' g)).symm); (qB, QuotientGroup.mk ⟨_, hd⟩)
      refine Finite.of_injective f_inj fun a b h ↦ ?_; have hqB := congrArg Prod.fst h; dsimp only [f_inj] at hqB; have hp2 := congrArg Prod.snd h; dsimp only [f_inj] at hp2; have hZ := QuotientGroup.eq.mp hp2
      change (((toB a).out⁻¹ * a.out).1)⁻¹ * ((toB b).out⁻¹ * b.out).1 ∈ Z at hZ; rw [hqB] at hZ; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]; change (a.out⁻¹ * b.out).1 ∈ Z; simpa [mul_assoc] using hZ
    let _ := Fintype.ofFinite G_x; let _ := Fintype.ofFinite X
    let _ : MulAction G_x X :=
      { smul g x₀ := Quotient.liftOn' g (fun s ↦ Quotient.liftOn' x₀ (fun p ↦ QuotientGroup.mk (⟨s.1, s.2.1⟩ * p)) fun p₁ p₂ hp ↦ QuotientGroup.eq.mpr (by have hp' : p₁⁻¹ * p₂ ∈ T.subgroupOf P := QuotientGroup.leftRel_apply.mp hp; change (⟨s.1, s.2.1⟩ * p₁)⁻¹ * (⟨s.1, s.2.1⟩ * p₂) ∈ T.subgroupOf P; simpa [Subgroup.mem_subgroupOf, mul_assoc] using hp')) (fun s₁ s₂ h ↦ by induction x₀ using Quotient.inductionOn' with | h p => have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S_P := QuotientGroup.leftRel_apply.mp h; apply QuotientGroup.eq.mpr; change (⟨s₁.1, s₁.2.1⟩ * p)⁻¹ * (⟨s₂.1, s₂.2.1⟩ * p) ∈ T.subgroupOf P; simpa [Subgroup.mem_subgroupOf, mul_assoc] using hZT (hZ_conj p.1⁻¹ (P.inv_mem p.2) _ hs')), one_smul x₀ := by induction x₀ using Quotient.inductionOn' with | h p => change QuotientGroup.mk ((1 : P) * p) = QuotientGroup.mk p; simp, mul_smul g₁ g₂ x₀ := by induction g₁ using Quotient.inductionOn' with | h s₁ => induction g₂ using Quotient.inductionOn' with | h s₂ => induction x₀ using Quotient.inductionOn' with | h p => change QuotientGroup.mk (⟨(s₁ * s₂).1, _⟩ * p) = QuotientGroup.mk (⟨s₁.1, _⟩ * (⟨s₂.1, _⟩ * p)); congr 1; ext1; simp [mul_assoc] }
    let eOrb : Quotient (MulAction.orbitRel G_x X) ≃ {r : Quotient (genDoubleCoset ι K T) // π r = q} :=
      Equiv.ofBijective (fun o ↦ Quotient.liftOn' o (fun x₀ ↦ ⟨Quotient.liftOn' x₀ (fun p ↦ Quotient.mk (genDoubleCoset ι K T) (ι p⁻¹.1 * x)) (fun p₁ p₂ hp ↦ Quotient.sound (s := genDoubleCoset ι K T) (by have hp' : p₁⁻¹ * p₂ ∈ T.subgroupOf P := QuotientGroup.leftRel_apply.mp hp; exact ⟨⟨(p₁⁻¹ * p₂).1⁻¹, T.inv_mem hp'⟩, 1, by simp [map_inv, map_mul, mul_assoc]⟩)), (by induction x₀ using Quotient.inductionOn' with | h p => exact (Quotient.sound (s := genDoubleCoset ι K P) ⟨p⁻¹, 1, by simp [x]⟩).symm.trans (Quotient.out_eq q))⟩)
        fun x₁ x₂ ⟨g, hg⟩ ↦ Subtype.ext (by subst hg; induction g using Quotient.inductionOn' with | h s => induction x₂ using Quotient.inductionOn' with | h p₂ => obtain ⟨u, hu, hus⟩ := s.2.2; have hus' : ι s.1 = x * u * x⁻¹ := (by simpa [MulAut.conj_apply] using hus.symm); exact (Quotient.sound (s := genDoubleCoset ι K T) ⟨1, ⟨u⁻¹, K.inv_mem hu⟩, by change ι (⟨s.1, s.2.1⟩ * p₂)⁻¹.1 * x = ι 1 * (ι p₂⁻¹.1 * x) * u⁻¹; simp only [Subgroup.coe_inv, Subgroup.coe_mul, map_inv, map_mul, map_one, one_mul, mul_inv_rev]; rw [hus']; group⟩).symm))
        ⟨fun o₁ o₂ h ↦ by induction o₁ using Quotient.inductionOn' with | h x₁ => induction o₂ using Quotient.inductionOn' with | h x₂ => induction x₁ using Quotient.inductionOn' with | h p₁ => induction x₂ using Quotient.inductionOn' with | h p₂ =>
          obtain ⟨t, u, htu⟩ := Quotient.exact (congrArg Subtype.val h); have hs : p₁.1 * t.1⁻¹ * p₂⁻¹.1 ∈ S_P := ⟨P.mul_mem (P.mul_mem p₁.2 (hTP (T.inv_mem t.2))) (P.inv_mem p₂.2), ⟨u.1, u.2, by have htu' : ι t.1⁻¹ * ι p₂⁻¹.1 * x = ι p₁⁻¹.1 * x * u.1 := (by rw [mul_assoc, htu, map_inv]; group); rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, show x * u.1 * x⁻¹ = (ι p₁⁻¹.1)⁻¹ * (ι p₁⁻¹.1 * x * u.1) * x⁻¹ by group, ← htu']; simp [map_mul, map_inv]; group⟩⟩
          exact Quotient.sound ⟨QuotientGroup.mk ⟨_, hs⟩, QuotientGroup.eq.mpr (by change (⟨p₁.1 * t.1⁻¹ * p₂⁻¹.1, hs.1⟩ * p₂)⁻¹ * p₁ ∈ T.subgroupOf P; simp [Subgroup.mem_subgroupOf, mul_assoc])⟩,
         fun ⟨r, hr⟩ ↦ by obtain ⟨p, u, hp⟩ := Quotient.exact ((Quotient.out_eq q).trans (hr.symm.trans (hπ_mk r))); exact ⟨Quotient.mk _ (QuotientGroup.mk p⁻¹), Subtype.ext (by change Quotient.mk (genDoubleCoset ι K T) (ι (p⁻¹)⁻¹.1 * x) = r; rw [inv_inv, ← show r.out * u⁻¹.1 = ι p.1 * x by dsimp [x]; rw [hp]; group]; exact (Quotient.sound (s := genDoubleCoset ι K T) ⟨1, u⁻¹, by simp⟩).symm.trans (Quotient.out_eq r))⟩⟩
    have hstab_eq (o : Quotient (MulAction.orbitRel G_x X)) : genStabCard ι K Z T (eOrb o).1.out = Fintype.card (MulAction.stabilizer G_x o.out) := by
      obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep o.out; rw [← genStabCard_eq_of_equiv ι K Z T (fun t ht z hz ↦ hZ_conj t (hTP ht) z hz) (Quotient.exact ((show (eOrb o).1 = _ from by rw [← Quotient.out_eq o, ← hp₀]; rfl).symm.trans (Quotient.out_eq _).symm))]
      let S_T' := T ⊓ (K.map (MulAut.conj (ι p₀⁻¹.1 * x)).toMonoidHom).comap ι; have hconj_mem {s' : H} (hs' : s' ∈ S_T') : p₀.1 * s' * p₀⁻¹.1 ∈ S_P := ⟨P.mul_mem (P.mul_mem p₀.2 (hTP hs'.1)) (P.inv_mem p₀.2), by obtain ⟨k, hk, hks⟩ := hs'.2; exact ⟨k, hk, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hks ⊢; rw [map_mul, map_mul, ← hks, Subgroup.coe_inv, map_inv]; group⟩⟩
      let eStab : (S_T' ⧸ Z.subgroupOf S_T') ≃ MulAction.stabilizer G_x o.out := Equiv.ofBijective (Quotient.liftOn' · (fun s' ↦ ⟨QuotientGroup.mk ⟨p₀.1 * s'.1 * p₀⁻¹.1, hconj_mem s'.2⟩, by rw [MulAction.mem_stabilizer_iff, ← hp₀]; apply QuotientGroup.eq.mpr; change (⟨p₀.1 * s'.1 * p₀⁻¹.1, _⟩ * p₀)⁻¹ * p₀ ∈ T.subgroupOf P; simpa [Subgroup.mem_subgroupOf, mul_assoc] using T.inv_mem s'.2.1⟩) fun a b hab ↦ Subtype.ext (QuotientGroup.eq.mpr (by have hab' : a⁻¹ * b ∈ Z.subgroupOf S_T' := QuotientGroup.leftRel_apply.mp hab; change ((⟨p₀.1 * a.1 * p₀⁻¹.1, hconj_mem a.2⟩ : S_P)⁻¹ * (⟨p₀.1 * b.1 * p₀⁻¹.1, hconj_mem b.2⟩ : S_P)).1 ∈ Z; simpa [mul_assoc] using hZ_conj p₀.1 p₀.2 _ hab')))
        ⟨fun a b h ↦ by induction a using Quotient.inductionOn' with | h s₁ => induction b using Quotient.inductionOn' with | h s₂ => have h1 : (⟨p₀.1 * s₁.1 * p₀⁻¹.1, hconj_mem s₁.2⟩ : S_P)⁻¹ * ⟨p₀.1 * s₂.1 * p₀⁻¹.1, hconj_mem s₂.2⟩ ∈ Z.subgroupOf S_P := QuotientGroup.eq.mp (show (QuotientGroup.mk ⟨p₀.1 * s₁.1 * p₀⁻¹.1, hconj_mem s₁.2⟩ : G_x) = QuotientGroup.mk ⟨p₀.1 * s₂.1 * p₀⁻¹.1, hconj_mem s₂.2⟩ from congrArg Subtype.val h); exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using hZ_conj p₀.1⁻¹ (P.inv_mem p₀.2) _ (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using h1 : p₀.1 * (s₁.1⁻¹ * s₂.1) * p₀.1⁻¹ ∈ Z)),
         fun ⟨g, hg⟩ ↦ by induction g using Quotient.inductionOn' with | h y => rw [MulAction.mem_stabilizer_iff, ← hp₀] at hg; obtain ⟨k, hk, hky⟩ := y.2.2; have hyT : p₀⁻¹ * (⟨y.1, y.2.1⟩ * p₀) ∈ T.subgroupOf P := QuotientGroup.leftRel_apply.mp (Quotient.exact (s := QuotientGroup.leftRel (T.subgroupOf P)) hg.symm); exact ⟨QuotientGroup.mk ⟨_, ⟨by simpa [Subgroup.mem_subgroupOf, mul_assoc] using hyT, k, hk, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hky ⊢; rw [map_mul, map_mul, ← hky, Subgroup.coe_inv, map_inv]; group⟩⟩, Subtype.ext (QuotientGroup.eq.mpr (by simp [mul_assoc]))⟩⟩
      exact (Nat.card_congr eStab).trans Nat.card_eq_fintype_card
    have horb_sum : ∑ o : Quotient (MulAction.orbitRel G_x X), (genStabCard ι K Z T (eOrb o).1.out : ℂ)⁻¹ = (Nat.card X : ℂ) * (genStabCard ι K Z P x : ℂ)⁻¹ := by
      have hcard_Gx : Fintype.card G_x = genStabCard ι K Z P x := Nat.card_eq_fintype_card.symm; have hGx_ne : (Fintype.card G_x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have horb_eq (o : Quotient (MulAction.orbitRel G_x X)) : (Fintype.card {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} : ℂ) * (Fintype.card (MulAction.stabilizer G_x o.out) : ℂ) = (Fintype.card G_x : ℂ) := by
        let H_o := MulAction.stabilizer G_x o.out; let e_o : G_x ⧸ H_o ≃ {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} := Equiv.ofBijective (fun c ↦ ⟨c.out • o.out, (Quotient.sound (s := MulAction.orbitRel G_x X) ⟨c.out, rfl⟩).trans (Quotient.out_eq o)⟩) ⟨fun c₁ c₂ h ↦ by rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, eq_comm]; exact QuotientGroup.eq.mpr (by rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact congrArg Subtype.val h), fun ⟨x₀, hx₀⟩ ↦ by obtain ⟨g, hg⟩ := Quotient.exact (hx₀.trans (Quotient.out_eq o).symm); let c := QuotientGroup.mk (s := H_o) g; have hs' : g⁻¹ * c.out ∈ H_o := QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm; exact ⟨c, Subtype.ext (by dsimp only at hg ⊢; rw [show c.out = g * (g⁻¹ * c.out) by group, mul_smul, MulAction.mem_stabilizer_iff.mp hs', hg])⟩⟩
        let e_g : G_x ≃ (G_x ⧸ H_o) × H_o := ⟨fun g ↦ let c := QuotientGroup.mk (s := H_o) g; (c, ⟨c.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩), fun p ↦ p.1.out * p.2.1, fun _ ↦ by simp, fun ⟨c, s⟩ ↦ Prod.ext (by rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]; simp) (Subtype.ext (by have hc : QuotientGroup.mk (s := H_o) (c.out * s.1) = c := (by rw [← QuotientGroup.out_eq' c]; exact QuotientGroup.eq.mpr (by simp)); dsimp only; rw [hc]; group))⟩
        rw [← Fintype.card_congr e_o]; exact_mod_cast (Fintype.card_prod (G_x ⧸ H_o) H_o).symm.trans (Fintype.card_congr e_g).symm
      calc ∑ o : Quotient (MulAction.orbitRel G_x X), (genStabCard ι K Z T (eOrb o).1.out : ℂ)⁻¹ = ∑ o, (Fintype.card (MulAction.stabilizer G_x o.out) : ℂ)⁻¹ := Finset.sum_congr rfl fun o _ ↦ by rw [hstab_eq o]
        _ = ∑ o, (Fintype.card {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} : ℂ) * (Fintype.card G_x : ℂ)⁻¹ := Finset.sum_congr rfl fun o _ ↦ by have hst_ne : (Fintype.card (MulAction.stabilizer G_x o.out) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; field_simp [hst_ne, hGx_ne]; rw [mul_comm]; exact (horb_eq o).symm
        _ = (∑ o, (Fintype.card {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} : ℂ)) * (Fintype.card G_x : ℂ)⁻¹ := (Finset.sum_mul _ _ _).symm
        _ = (Nat.card X : ℂ) * (genStabCard ι K Z P x : ℂ)⁻¹ := by rw [← hcard_Gx, ← Nat.card_eq_fintype_card]; congr 1; norm_cast; simpa [Fintype.card_subtype] using (Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (MulAction.orbitRel G_x X)) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    let eSub : {r : Quotient (genDoubleCoset ι K T) // π r = q} ≃ (hsupp_T.toFinset.filter (fun r ↦ π r = q)) := ⟨fun r ↦ ⟨r.1, Finset.mem_filter.mpr ⟨hsupp_T.mem_toFinset.mpr (show f r.1.out ≠ 0 by rw [hπ_val, r.2]; exact hsupp.mem_toFinset.mp hq), r.2⟩⟩, fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hf_o (o : Quotient (MulAction.orbitRel G_x X)) : f ((eOrb.trans eSub) o).1.out = f x := by rw [hπ_val]; exact congrArg (fun z ↦ f z.out) (eOrb o).2
    rw [← Finset.sum_coe_sort (hsupp_T.toFinset.filter (fun r ↦ π r = q)), ← Equiv.sum_comp (eOrb.trans eSub) (fun r ↦ (genStabCard ι K Z T r.1.out : ℂ)⁻¹ * f r.1.out)]; change (∑ o : Quotient (MulAction.orbitRel G_x X), (genStabCard ι K Z T (eOrb o).1.out : ℂ)⁻¹ * f ((eOrb.trans eSub) o).1.out) = _; simp_rw [hf_o, ← Finset.sum_mul, horb_sum]; dsimp [x]; ring
  rw [tsum_eq_sum (s := hsupp.toFinset) (fun q hq ↦ by rw [show f q.out = 0 by simpa using hq, mul_zero]), tsum_eq_sum (s := hsupp_T.toFinset) (fun r hr ↦ by rw [show f r.out = 0 by simpa using hr, mul_zero]), Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := hsupp_T.toFinset) (t := hsupp.toFinset) (g := π) (fun r hr ↦ hsupp.mem_toFinset.mpr (show f (π r).out ≠ 0 by rw [← hπ_val]; exact hsupp_T.mem_toFinset.mp hr)) (fun r ↦ (genStabCard ι K Z T r.out : ℂ)⁻¹ * f r.out)]
  exact Finset.sum_congr rfl fun q hq ↦ (hfib_sum q hq).symm

private def elemCentralizer {H : Type*} [Group H] (x : H) : Subgroup H where
  carrier := {t | t * x = x * t}; one_mem' := by simp
  mul_mem' {a b} ha hb := by show a * b * x = x * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by show a⁻¹ * x = x * a⁻¹; rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_assoc, mul_inv_cancel, mul_one]

private lemma quat_not_center_of_ell {D : QuatAlg F} {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) : δ ∉ D.centerUnits := by
  rintro ⟨c, hc⟩; obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F)); have hT : D.trd δ.val = 2 * (c : F) := (by rw [← hc]; simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd]); have hN : D.nrd δ.val = (c : F) ^ 2 := (by rw [← hc]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq])
  have h0 := congrArg (realEmb τ) (show (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ^ 2 - 4 * (γ.det : F) = 0 by rw [← htr, ← hnrd, hT, hN]; ring); simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero] at h0; linarith [hγ τ]

omit [IsTotallyReal F] in
private lemma proj_quot_iso_range {H : Type*} [Group H] (Z P : Subgroup H) (x : H) (hZ : ∀ z ∈ Z, ∀ g : H, g * z = z * g) (hP : ∀ t : H, t ∈ P ↔ t * x * t⁻¹ * x⁻¹ ∈ Z) : ∃ χ : P →* Z, Nonempty ((P ⧸ (elemCentralizer x).subgroupOf P) ≃ χ.range) ∧ ∀ z : Z, z ∈ χ.range ↔ ∃ t : H, t * x * t⁻¹ = z.1 * x := by
  let χ : P →* Z := { toFun t := ⟨t.1 * x * t.1⁻¹ * x⁻¹, (hP t.1).mp t.2⟩, map_one' := Subtype.ext (by simp), map_mul' t₁ t₂ := Subtype.ext (by
    change (t₁.1 * t₂.1) * x * (t₁.1 * t₂.1)⁻¹ * x⁻¹ = (t₁.1 * x * t₁.1⁻¹ * x⁻¹) * (t₂.1 * x * t₂.1⁻¹ * x⁻¹)
    have h2 := hZ _ ((hP t₂.1).mp t₂.2) t₁.1; have h1 := hZ _ ((hP t₁.1).mp t₁.2) (t₂.1 * x * t₂.1⁻¹ * x⁻¹)
    rw [show (t₁.1 * t₂.1) * x * (t₁.1 * t₂.1)⁻¹ * x⁻¹ = t₁.1 * (t₂.1 * x * t₂.1⁻¹ * x⁻¹) * (x * t₁.1⁻¹ * x⁻¹) by group, h2, show (t₂.1 * x * t₂.1⁻¹ * x⁻¹) * t₁.1 * (x * t₁.1⁻¹ * x⁻¹) = (t₂.1 * x * t₂.1⁻¹ * x⁻¹) * (t₁.1 * x * t₁.1⁻¹ * x⁻¹) by group]; exact h1) }
  let e : (P ⧸ (elemCentralizer x).subgroupOf P) ≃ χ.range := Equiv.ofBijective (Quotient.liftOn' · (fun t ↦ ⟨χ t, t, rfl⟩) fun t₁ t₂ h ↦ Subtype.ext (Subtype.ext (by
    have hcomm : (t₁.1⁻¹ * t₂.1) * x = x * (t₁.1⁻¹ * t₂.1) := QuotientGroup.leftRel_apply.mp h
    have hconj : t₂.1 * x * t₂.1⁻¹ = t₁.1 * x * t₁.1⁻¹ := (by rw [show t₂.1 * x * t₂.1⁻¹ = t₁.1 * ((t₁.1⁻¹ * t₂.1) * x) * t₂.1⁻¹ by group, hcomm]; group)
    change t₁.1 * x * t₁.1⁻¹ * x⁻¹ = t₂.1 * x * t₂.1⁻¹ * x⁻¹; rw [hconj])))
    ⟨fun a b h ↦ by induction a using Quotient.inductionOn' with | h t₁ => induction b using Quotient.inductionOn' with | h t₂ =>
      apply QuotientGroup.eq.mpr; have h1 : t₁.1 * x * t₁.1⁻¹ * x⁻¹ = t₂.1 * x * t₂.1⁻¹ * x⁻¹ := congrArg (Subtype.val ∘ Subtype.val) h
      change (t₁.1⁻¹ * t₂.1) * x = x * (t₁.1⁻¹ * t₂.1); rw [show (t₁.1⁻¹ * t₂.1) * x = t₁.1⁻¹ * ((t₂.1 * x * t₂.1⁻¹ * x⁻¹) * x * t₂.1) by group, ← h1]; group, fun ⟨z, t, ht⟩ ↦ ⟨QuotientGroup.mk t, Subtype.ext ht⟩⟩
  exact ⟨χ, ⟨e⟩, fun z ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, by have := congrArg Subtype.val ht; dsimp [χ] at this; rw [← this]; group⟩, fun ⟨t, ht⟩ ↦ ⟨⟨t, (hP t).mpr (by rw [show t * x * t⁻¹ * x⁻¹ = z.1 by rw [ht]; group]; exact z.2)⟩, Subtype.ext (by dsimp [χ]; rw [ht]; group)⟩⟩⟩

omit [NumberField F] [IsTotallyReal F] in
private lemma card_subgroup_le_two {G : Type*} [Group G] (R : Subgroup G) (s : G) (hs1 : s ≠ 1) (hR : ∀ x ∈ R, x = 1 ∨ x = s) : Finite R ∧ Nat.card R = if s ∈ R then 2 else 1 := by
  classical
  by_cases hs : s ∈ R
  · let e : R ≃ Fin 2 := ⟨fun x ↦ if x.1 = 1 then 0 else 1, fun i ↦ if i = 0 then 1 else ⟨s, hs⟩, fun x ↦ Subtype.ext (by rcases hR x.1 x.2 with h | h <;> simp [h, hs1]), fun i ↦ by fin_cases i <;> simp [hs1]⟩; exact ⟨Finite.of_equiv _ e.symm, by simp [hs, Nat.card_congr e]⟩
  · let e : R ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 1, fun x ↦ Subtype.ext ((hR x.1 x.2).resolve_right fun h ↦ hs (h ▸ x.2)).symm, fun _ ↦ rfl⟩; exact ⟨Finite.of_equiv _ e.symm, by simp [hs, Nat.card_congr e]⟩

private lemma centralizer_index_eq (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) :
    Finite (gl2ProjCentralizer 𝔫 γ ⧸ (elemCentralizer γ).subgroupOf (gl2ProjCentralizer 𝔫 γ)) ∧ Finite (quatProjCentralizer D (D.K1Quat e 𝔫) δ ⧸ (elemCentralizer δ).subgroupOf (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) ∧
      Nat.card (gl2ProjCentralizer 𝔫 γ ⧸ (elemCentralizer γ).subgroupOf (gl2ProjCentralizer 𝔫 γ)) = Nat.card (quatProjCentralizer D (D.K1Quat e 𝔫) δ ⧸ (elemCentralizer δ).subgroupOf (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) ∧ 0 < Nat.card (quatProjCentralizer D (D.K1Quat e 𝔫) δ ⧸ (elemCentralizer δ).subgroupOf (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) := by
  let K := D.K1Quat e 𝔫; let Z_G := gl2CenterUnitsIn 𝔫; let Z_D := D.centerUnitsIn K
  have hZ_G : ∀ z ∈ Z_G, ∀ g : GL (Fin 2) F, g * z = z * g := by rintro _ ⟨⟨a, rfl⟩, _⟩ g; exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hZ_D : ∀ z ∈ Z_D, ∀ g : D.Carrierˣ, g * z = z * g := by rintro _ ⟨⟨a, rfl⟩, _⟩ g; exact Units.ext (Algebra.commutes a.val g.val).symm
  obtain ⟨χ_G, ⟨eG⟩, hG⟩ := proj_quot_iso_range Z_G (gl2ProjCentralizer 𝔫 γ) γ hZ_G fun _ ↦ Iff.rfl; obtain ⟨χ_D, ⟨eD⟩, hD⟩ := proj_quot_iso_range Z_D (quatProjCentralizer D K δ) δ hZ_D fun _ ↦ Iff.rfl; have hnc := quat_not_center_of_ell hγ htr hnrd; have hm1_ne : (-1 : Fˣ) ≠ 1 := fun h ↦ (by norm_num : (-1 : F) ≠ 1) (congrArg Units.val h)
  have hG_or (z : Z_G) (hz : z ∈ χ_G.range) : z.1 = 1 ∨ z.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
    obtain ⟨t, ht⟩ := (hG z).mp hz; obtain ⟨⟨a, ha⟩, _⟩ := z.2; have hdet := congrArg (fun u : GL (Fin 2) F ↦ u.det) ht; simp only [map_mul, map_inv, ← ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
    have ha2 : (a : F) ^ 2 = 1 := congrArg Units.val (mul_right_cancel (b := γ.det) (by rw [← hdet, mul_assoc, mul_comm γ.det (t.det⁻¹), ← mul_assoc, mul_inv_cancel]) : a ^ 2 = 1)
    rcases mul_eq_zero.mp (by linear_combination ha2 : ((a : F) - 1) * ((a : F) + 1) = 0) with h | h
    · exact Or.inl (by rw [← ha, show a = 1 from Units.ext (sub_eq_zero.mp h), map_one])
    · exact Or.inr (by rw [← ha, show a = -1 from Units.ext (eq_neg_of_add_eq_zero_left h)])
  have hD_or (z : Z_D) (hz : z ∈ χ_D.range) : z.1 = 1 ∨ z.1 = D.centerUnitsHom (-1) := by
    obtain ⟨t, ht⟩ := (hD z).mp hz; obtain ⟨⟨a, ha⟩, _⟩ := z.2; have hn := congrArg (fun u : D.Carrierˣ ↦ D.nrd u.val) ht; change D.nrd (t.val * δ.val * t.inv) = D.nrd (z.1.val * δ.val) at hn
    have hnt : D.nrd t.val * D.nrd t.inv = 1 := (by rw [← map_mul, t.val_inv, map_one]); have hnz : D.nrd z.1.val = (a : F) ^ 2 := (by rw [← ha]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq])
    have hnd : D.nrd δ.val ≠ 0 := fun h0 ↦ (by have h1 : D.nrd (1 : D.Carrier) = 0 := (by rw [← δ.val_inv, map_mul, h0, zero_mul]); simp [QuatAlg.nrd, quatNrd] at h1); have ha2 : (a : F) ^ 2 = 1 := mul_right_cancel₀ hnd (by rw [← hnz, ← map_mul, ← hn, map_mul, map_mul, mul_right_comm, hnt, one_mul])
    rcases mul_eq_zero.mp (by linear_combination ha2 : ((a : F) - 1) * ((a : F) + 1) = 0) with h | h
    · exact Or.inl (by rw [← ha, show a = 1 from Units.ext (sub_eq_zero.mp h), map_one])
    · exact Or.inr (by rw [← ha, show a = -1 from Units.ext (eq_neg_of_add_eq_zero_left h)])
  by_cases hm1 : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) ∈ Z_G
  · have hm1_D : D.centerUnitsHom (-1) ∈ Z_D := (adelicSplitIso_centerUnitsIn_iff D e 𝔫 (-1)).mpr hm1; let sG : Z_G := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1), hm1⟩; let sD : Z_D := ⟨D.centerUnitsHom (-1), hm1_D⟩
    have hsG1 : sG ≠ 1 := fun h ↦ hm1_ne (Units.ext (by simpa [sG, Matrix.GeneralLinearGroup.coe_scalar] using congrFun (congrFun (congrArg (fun u : Z_G ↦ (u.1 : Matrix (Fin 2) (Fin 2) F)) h) 0) 0)); have hsD1 : sD ≠ 1 := fun h ↦ hm1_ne (Units.ext (by simpa [sD, QuatAlg.centerUnitsHom] using congrArg (fun u : Z_D ↦ u.1.val.re) h))
    obtain ⟨_, hcardG⟩ := card_subgroup_le_two χ_G.range sG hsG1 fun z hz ↦ (hG_or z hz).imp Subtype.ext Subtype.ext; obtain ⟨_, hcardD⟩ := card_subgroup_le_two χ_D.range sD hsD1 fun z hz ↦ (hD_or z hz).imp Subtype.ext Subtype.ext
    have hiffG : sG ∈ χ_G.range ↔ Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = 0 := by rw [hG, gl2_conj_iff_trace_det_eq hγ, show Matrix.trace ((sG.1 * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = -Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) by simp [sG, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two]; ring, show (sG.1 * γ).det = γ.det by simp [sG, Matrix.GeneralLinearGroup.det_scalar]]; exact ⟨fun ⟨h, _⟩ ↦ (mul_eq_zero.mp (by linear_combination h : (2 : F) * _ = 0)).resolve_left two_ne_zero, fun h ↦ ⟨by simp [h], rfl⟩⟩
    have hiffD : sD ∈ χ_D.range ↔ D.trd δ.val = 0 := by rw [hD, quat_conj_iff_trd_nrd_eq D hdef hnc]; have hval : (sD.1 * δ).val = -δ.val := (by ext <;> simp [sD, QuatAlg.centerUnitsHom]); rw [show D.trd (sD.1 * δ).val = -D.trd δ.val by rw [hval]; simp [QuatAlg.trd, quatTrd], show D.nrd (sD.1 * δ).val = D.nrd δ.val by rw [hval]; simp [QuatAlg.nrd, quatNrd]]; exact ⟨fun ⟨h, _⟩ ↦ (mul_eq_zero.mp (by linear_combination h : (2 : F) * _ = 0)).resolve_left two_ne_zero, fun h ↦ ⟨by simp [h], rfl⟩⟩
    exact ⟨Finite.of_equiv _ eG.symm, Finite.of_equiv _ eD.symm, by rw [Nat.card_congr eG, Nat.card_congr eD, hcardG, hcardD, hiffG, hiffD, htr], by rw [Nat.card_congr eD, hcardD]; split_ifs <;> omega⟩
  · have hm1_D : D.centerUnitsHom (-1) ∉ Z_D := fun h ↦ hm1 ((adelicSplitIso_centerUnitsIn_iff D e 𝔫 (-1)).mp h); have heG1 : χ_G.range ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 1, fun z ↦ Subtype.ext (Subtype.ext ((hG_or z.1 z.2).resolve_right fun h ↦ hm1 (h ▸ z.1.2)).symm), fun _ ↦ rfl⟩; have heD1 : χ_D.range ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 1, fun z ↦ Subtype.ext (Subtype.ext ((hD_or z.1 z.2).resolve_right fun h ↦ hm1_D (h ▸ z.1.2)).symm), fun _ ↦ rfl⟩
    have _ := Finite.of_equiv _ heG1.symm; have _ := Finite.of_equiv _ heD1.symm; exact ⟨Finite.of_equiv _ eG.symm, Finite.of_equiv _ eD.symm, by rw [Nat.card_congr eG, Nat.card_congr eD, Nat.card_congr heG1, Nat.card_congr heD1], by rw [Nat.card_congr eD, Nat.card_congr heD1]; simp⟩

omit [IsTotallyReal F] in
private lemma isOpen_K1Quat (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) : IsOpen ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).preimage e.isHomeomorph.continuous

omit [IsTotallyReal F] in
private lemma isCompact_K1Quat (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) : IsCompact ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := by
  obtain ⟨_, g, hg₁, hg₂, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp e.isHomeomorph; exact (show ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) = g '' (K1 𝔫 : Set _) from by ext x; exact ⟨fun hx ↦ ⟨e.toMulEquiv x, hx, hg₁ x⟩, fun ⟨y, _, hx⟩ ↦ by rw [← hx]; change e.toMulEquiv (g y) ∈ K1 𝔫; rwa [hg₂ y]⟩) ▸ (isCompact_level1 F 𝔫.1).image hg_cont

private lemma finite_quat_toroidal_stab (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) (δ : D.Carrierˣ) (g : D.QuatAdelic) : Finite (↥(elemCentralizer δ ⊓ ((D.K1Quat e 𝔫).map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸ (D.centerUnitsIn (D.K1Quat e 𝔫)).subgroupOf _) := by
  let K := D.K1Quat e 𝔫; let S_T := elemCentralizer δ ⊓ D.cosetStab K g; let i : S_T →* D.cosetStab K g := Subgroup.inclusion inf_le_right; have _ : Finite (D.cosetStab K g ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K g)) := finite_cosetStab_quot D hdef K (isOpen_K1Quat D e 𝔫) (isCompact_K1Quat D e 𝔫) g
  refine Finite.of_injective (Quotient.map' i fun a b h ↦ QuotientGroup.leftRel_apply.mpr (by have h' : a⁻¹ * b ∈ (D.centerUnitsIn K).subgroupOf S_T := QuotientGroup.leftRel_apply.mp h; change (i a)⁻¹ * i b ∈ (D.centerUnitsIn K).subgroupOf (D.cosetStab K g); exact h')) fun a b h ↦ by induction a using Quotient.inductionOn' with | h s₁ => induction b using Quotient.inductionOn' with | h s₂ => have h1 := QuotientGroup.eq.mp (show (QuotientGroup.mk (i s₁) : D.cosetStab K g ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K g)) = QuotientGroup.mk (i s₂) from h); exact QuotientGroup.eq.mpr h1

private lemma finite_quat_ell_support (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (δ : D.Carrierˣ) : Set.Finite {q : Quotient (genDoubleCoset D.diagEmb (D.K1Quat e 𝔫) (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) | φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out)) ≠ 0} := by
  classical
  let K := D.K1Quat e 𝔫; let hopen := isOpen_K1Quat D e 𝔫; let hcpt := isCompact_K1Quat D e 𝔫; have _ : Finite (QuatDoubleCoset D K) := D.finite_quatDoubleCoset_of_definite hdef K hopen; let Z := D.centerUnitsIn K; have hdec (q : Quotient (genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ))) := quatDoubleCoset_eq_exists (D := D) (K := K) q.out
  let pair (q : Quotient (genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ))) : QuatDoubleCoset D K × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) := let q₀ := Quotient.mk (quatDoubleCosetSetoid D K) q.out; let α := (hdec q).choose; (q₀, QuotientGroup.mk (e.toMulEquiv (q₀.out⁻¹ * D.diagEmb (α⁻¹ * δ * α) * q₀.out)))
  let S := {q : Quotient (genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ)) | φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out)) ≠ 0}
  have hpair_mem {q} (hq : q ∈ S) : (pair q).2 ∈ hφ.2.2.toFinset := by
    obtain ⟨u, hu⟩ := (hdec q).choose_spec; rw [Set.Finite.mem_toFinset]; obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (e.toMulEquiv ((pair q).1.out⁻¹ * D.diagEmb ((hdec q).choose⁻¹ * δ * (hdec q).choose) * (pair q).1.out)); change φ (pair q).2.out ≠ 0; rw [show (pair q).2.out = _ from hk, hφ.2.1 k k.2]
    have heq : q.out⁻¹ * D.diagEmb δ * q.out = u.1⁻¹ * ((pair q).1.out⁻¹ * D.diagEmb ((hdec q).choose⁻¹ * δ * (hdec q).choose) * (pair q).1.out) * u.1 := by
      calc q.out⁻¹ * D.diagEmb δ * q.out = (D.diagEmb (hdec q).choose * (Quotient.mk (quatDoubleCosetSetoid D K) q.out).out * u.1)⁻¹ * D.diagEmb δ * (D.diagEmb (hdec q).choose * (Quotient.mk (quatDoubleCosetSetoid D K) q.out).out * u.1) := by rw [← hu]
        _ = u.1⁻¹ * ((pair q).1.out⁻¹ * D.diagEmb ((hdec q).choose⁻¹ * δ * (hdec q).choose) * (pair q).1.out) * u.1 := by simp only [map_mul, map_inv, mul_inv_rev]; dsimp [pair]; group
    have hphi : φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out)) ≠ 0 := hq; rwa [heq, map_mul, map_mul, map_inv, hφ.2.1 (e.toMulEquiv u.1) u.2, hφ.1 (e.toMulEquiv u.1)⁻¹ ((K1 𝔫).inv_mem u.2)] at hphi
  have hfib (q₀ : QuatDoubleCoset D K) (r : hφ.2.2.toFinset) : Set.Finite {q : Quotient (genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ)) | q ∈ S ∧ pair q = (q₀, r.1)} := by
    by_cases hne : ∃ q₀', q₀' ∈ S ∧ pair q₀' = (q₀, r.1)
    · obtain ⟨q', _, hq'⟩ := hne; let β := (hdec q').choose; let Γ := D.cosetStab K q₀.out; let ψ : Γ →* D.Carrierˣ ⧸ Z := (QuotientGroup.mk' Z).comp Γ.subtype
      have hr : ψ.range = Γ.map (QuotientGroup.mk' Z) := (by ext x; exact ⟨fun ⟨⟨a, ha⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩); have hk : ψ.ker = Z.subgroupOf Γ := (by ext x; exact QuotientGroup.eq_one_iff _); have _ : Finite (Γ ⧸ Z.subgroupOf Γ) := finite_cosetStab_quot D hdef K hopen hcpt q₀.out; have _ : Finite (Γ.map (QuotientGroup.mk' Z)) := Finite.of_equiv _ (((QuotientGroup.quotientMulEquivOfEq hk.symm).trans (QuotientGroup.quotientKerEquivRange ψ)).trans (MulEquiv.subgroupCongr hr)).toEquiv
      let g_map : {q | q ∈ S ∧ pair q = (q₀, r.1)} → Γ.map (QuotientGroup.mk' Z) := fun ⟨q, _, hq⟩ ↦ let α := (hdec q).choose; have hp₀ : (Quotient.mk (quatDoubleCosetSetoid D K) q.out).out = q₀.out := congrArg (Quotient.out ∘ Prod.fst) hq; have hp' : (Quotient.mk (quatDoubleCosetSetoid D K) q'.out).out = q₀.out := congrArg (Quotient.out ∘ Prod.fst) hq'
        have hK1 : (e.toMulEquiv (q₀.out⁻¹ * D.diagEmb (β⁻¹ * δ * β) * q₀.out))⁻¹ * e.toMulEquiv (q₀.out⁻¹ * D.diagEmb (α⁻¹ * δ * α) * q₀.out) ∈ K1 𝔫 := (by apply QuotientGroup.eq.mp; have h1 := (congrArg Prod.snd hq').trans (congrArg Prod.snd hq).symm; dsimp [pair] at h1; exact (congrArg (fun z ↦ (QuotientGroup.mk (e.toMulEquiv (z⁻¹ * D.diagEmb (β⁻¹ * δ * β) * z)) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) hp').symm.trans (h1.trans (congrArg (fun z ↦ QuotientGroup.mk (e.toMulEquiv (z⁻¹ * D.diagEmb (α⁻¹ * δ * α) * z))) hp₀)))
        ⟨QuotientGroup.mk ((β⁻¹ * δ * β)⁻¹ * (α⁻¹ * δ * α)), Subgroup.mem_map_of_mem _ ⟨(q₀.out⁻¹ * D.diagEmb ((β⁻¹ * δ * β)⁻¹ * (α⁻¹ * δ * α)) * q₀.out), by have hgrp : q₀.out⁻¹ * D.diagEmb ((β⁻¹ * δ * β)⁻¹ * (α⁻¹ * δ * α)) * q₀.out = (q₀.out⁻¹ * D.diagEmb (β⁻¹ * δ * β) * q₀.out)⁻¹ * (q₀.out⁻¹ * D.diagEmb (α⁻¹ * δ * α) * q₀.out) := (by rw [map_mul, map_inv]; group); change e.toMulEquiv _ ∈ K1 𝔫; rw [hgrp, map_mul, map_inv]; exact hK1, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩⟩
      refine Set.finite_coe_iff.mp (Finite.of_injective g_map fun ⟨q₁, _, hq₁⟩ ⟨q₂, _, hq₂⟩ h ↦ Subtype.ext (by
        have hZ : ((hdec q₁).choose⁻¹ * δ * (hdec q₁).choose)⁻¹ * ((hdec q₂).choose⁻¹ * δ * (hdec q₂).choose) ∈ Z := (by simpa [mul_assoc] using QuotientGroup.eq.mp (congrArg Subtype.val h : QuotientGroup.mk (((β⁻¹ * δ * β)⁻¹ * ((hdec q₁).choose⁻¹ * δ * (hdec q₁).choose)) : D.Carrierˣ) = QuotientGroup.mk ((β⁻¹ * δ * β)⁻¹ * ((hdec q₂).choose⁻¹ * δ * (hdec q₂).choose))))
        have hconj := (D.instNormal_centerUnitsIn K).conj_mem _ (Z.inv_mem hZ) (δ * (hdec q₂).choose); rw [show (δ * (hdec q₂).choose) * (((hdec q₁).choose⁻¹ * δ * (hdec q₁).choose)⁻¹ * ((hdec q₂).choose⁻¹ * δ * (hdec q₂).choose))⁻¹ * (δ * (hdec q₂).choose)⁻¹ = ((hdec q₂).choose * (hdec q₁).choose⁻¹) * δ * ((hdec q₂).choose * (hdec q₁).choose⁻¹)⁻¹ * δ⁻¹ by group] at hconj
        let t : quatProjCentralizer D K δ := ⟨(hdec q₂).choose * (hdec q₁).choose⁻¹, hconj⟩; obtain ⟨u₁, hu₁⟩ := (hdec q₁).choose_spec; obtain ⟨u₂, hu₂⟩ := (hdec q₂).choose_spec; have hp1 : (Quotient.mk (quatDoubleCosetSetoid D K) q₁.out).out = q₀.out := congrArg (Quotient.out ∘ Prod.fst) hq₁; have hp2 : (Quotient.mk (quatDoubleCosetSetoid D K) q₂.out).out = q₀.out := congrArg (Quotient.out ∘ Prod.fst) hq₂
        refine (Quotient.out_eq q₁).symm.trans ((Quotient.sound (s := genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ)) ⟨t, ⟨u₁.1⁻¹ * u₂.1, K.mul_mem (K.inv_mem u₁.2) u₂.2⟩, ?_⟩).trans (Quotient.out_eq q₂))
        calc q₂.out = D.diagEmb (hdec q₂).choose * (Quotient.mk (quatDoubleCosetSetoid D K) q₂.out).out * u₂.1 := hu₂
          _ = D.diagEmb (hdec q₂).choose * (Quotient.mk (quatDoubleCosetSetoid D K) q₁.out).out * u₂.1 := congrArg (fun z ↦ D.diagEmb (hdec q₂).choose * z * u₂.1) (hp2.trans hp1.symm)
          _ = D.diagEmb ((hdec q₂).choose * (hdec q₁).choose⁻¹) * (D.diagEmb (hdec q₁).choose * (Quotient.mk (quatDoubleCosetSetoid D K) q₁.out).out * u₁.1) * (u₁.1⁻¹ * u₂.1) := by rw [map_mul, map_inv]; group
          _ = D.diagEmb t.1 * q₁.out * (u₁.1⁻¹ * u₂.1) := by rw [← hu₁]))
    · exact (show {q | q ∈ S ∧ pair q = (q₀, r.1)} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hne ⟨q, hq⟩).symm ▸ Set.finite_empty
  exact (Set.finite_iUnion fun p : QuatDoubleCoset D K × hφ.2.2.toFinset ↦ hfib p.1 p.2).subset fun q hq ↦ Set.mem_iUnion.mpr ⟨((pair q).1, ⟨(pair q).2, hpair_mem hq⟩), hq, Prod.ext rfl rfl⟩

omit [IsTotallyReal F] in
private lemma algebraMap_finAdele_injective : Function.Injective (algebraMap F 𝔸ᶠ[𝓞 F, F]) := by
  have h2_nu : ¬ IsUnit (2 : 𝓞 F) := by
    rintro ⟨u, hu⟩; have h2O : (2 : 𝓞 F) * ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hval : algebraMap ℚ F (1 / 2 : ℚ) = algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0); rw [← map_ofNat (algebraMap ℚ F) 2, ← map_mul]; norm_num; simpa [map_mul, map_ofNat] using (congrArg (algebraMap (𝓞 F) F) h2O).symm
    have hx : IsIntegral ℤ (algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F).2; rw [← hval] at hx; obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hx)
    have h2k : (2 * k : ℤ) = 1 := Int.cast_injective (α := ℚ) (by push_cast; rw [show (k : ℚ) = algebraMap ℤ ℚ k from rfl, hk]; norm_num); omega
  obtain ⟨m, hm, hm2⟩ := Ideal.exists_le_maximal _ (fun h ↦ h2_nu (Ideal.span_singleton_eq_top.mp h) : Ideal.span {(2 : 𝓞 F)} ≠ ⊤)
  let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm.isPrime, fun h0 ↦ by have h2m : (2 : 𝓞 F) ∈ m := hm2 (Ideal.subset_span rfl); rw [h0] at h2m; exact (two_ne_zero : (2 : 𝓞 F) ≠ 0) h2m⟩
  exact fun x y h ↦ (RingHom.injective (algebraMap F (New.LocField v))) ((FiniteAdeleRing.algebraMap_apply (𝓞 F) F x v).symm.trans ((congrArg (New.evalAt v) h).trans (FiniteAdeleRing.algebraMap_apply (𝓞 F) F y v)))

private lemma gl2_one_zero_ne_zero {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := fun h0 ↦ by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F)); have h1 := congrArg (realEmb τ) (show ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 - (γ : Matrix (Fin 2) (Fin 2) F) 1 1) ^ 2 = (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ^ 2 - 4 * (γ.det : F) by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.trace_fin_two, Matrix.det_fin_two, h0]; ring)
  simp only [map_sub, map_pow, map_mul, map_ofNat] at h1; linarith [hγ τ, sq_nonneg (realEmb τ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) - realEmb τ ((γ : Matrix (Fin 2) (Fin 2) F) 1 1))]

omit [IsTotallyReal F] in
private lemma quat_centralizer_span (D : QuatAlg F) {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) {t : D.Carrierˣ} (ht : t ∈ elemCentralizer δ) : ∃ a b : F, t.val = a • 1 + b • δ.val := by
  let δ₀ := δ.val - δ.val.re • (1 : D.Carrier); let t₀ := t.val - t.val.re • (1 : D.Carrier)
  have hcomm : t₀ * δ₀ = δ₀ * t₀ := by have htv : t.val * δ.val = δ.val * t.val := congrArg Units.val ht; simp only [t₀, δ₀, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul, htv]; simp only [mul_comm δ.val.re t.val.re]; abel
  have hci := congrArg QuaternionAlgebra.imI hcomm; have hcj := congrArg QuaternionAlgebra.imJ hcomm; have hck := congrArg QuaternionAlgebra.imK hcomm; simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hci hcj hck
  rw [show δ₀.re = 0 by simp [δ₀], show t₀.re = 0 by simp [t₀]] at hci hcj hck
  have hij : t₀.imI * δ₀.imJ = t₀.imJ * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hck : (2 : F) * (t₀.imI * δ₀.imJ - t₀.imJ * δ₀.imI) = 0)).resolve_left two_ne_zero)
  have hik : t₀.imI * δ₀.imK = t₀.imK * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcj : (2 : F) * D.a * (t₀.imI * δ₀.imK - t₀.imK * δ₀.imI) = 0)).resolve_left (mul_ne_zero two_ne_zero D.ha))
  have hjk : t₀.imJ * δ₀.imK = t₀.imK * δ₀.imJ := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hci : (2 : F) * D.b * (t₀.imJ * δ₀.imK - t₀.imK * δ₀.imJ) = 0)).resolve_left (mul_ne_zero two_ne_zero D.hb))
  have hne : δ₀.imI ≠ 0 ∨ δ₀.imJ ≠ 0 ∨ δ₀.imK ≠ 0 := by
    by_contra! hall; have hi0 : δ.val.imI = 0 := (by simpa [δ₀] using hall.1); have hj0 : δ.val.imJ = 0 := (by simpa [δ₀] using hall.2.1); have hk0 : δ.val.imK = 0 := (by simpa [δ₀] using hall.2.2)
    exact hnc ⟨Units.mk0 δ.val.re (fun h0 ↦ δ.ne_zero (QuaternionAlgebra.ext h0 hi0 hj0 hk0)), Units.ext (QuaternionAlgebra.ext rfl hi0.symm hj0.symm hk0.symm)⟩
  obtain ⟨b, hb⟩ : ∃ b : F, t₀ = b • δ₀ := hne.elim (fun hi ↦ ⟨t₀.imI / δ₀.imI, QuaternionAlgebra.ext (by simp [t₀, δ₀]) (by simp [div_mul_cancel₀ _ hi]) (by simp; field_simp [hi]; exact hij.symm) (by simp; field_simp [hi]; exact hik.symm)⟩)
    (fun h ↦ h.elim (fun hj ↦ ⟨t₀.imJ / δ₀.imJ, QuaternionAlgebra.ext (by simp [t₀, δ₀]) (by simp; field_simp [hj]; exact hij) (by simp [div_mul_cancel₀ _ hj]) (by simp; field_simp [hj]; exact hjk.symm)⟩)
      (fun hk ↦ ⟨t₀.imK / δ₀.imK, QuaternionAlgebra.ext (by simp [t₀, δ₀]) (by simp; field_simp [hk]; exact hik) (by simp; field_simp [hk]; exact hjk) (by simp [div_mul_cancel₀ _ hk])⟩))
  refine ⟨t.val.re - b * δ.val.re, b, ?_⟩; rw [show t.val = t.val.re • 1 + t₀ by ext <;> simp [t₀], hb]; ext <;> simp [δ₀]

private lemma gl2_centralizer_span {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) {s : GL (Fin 2) F} (hs : s ∈ elemCentralizer γ) : ∃ a b : F, (s : Matrix (Fin 2) (Fin 2) F) = a • 1 + b • (γ : Matrix (Fin 2) (Fin 2) F) := by
  have hc := gl2_one_zero_ne_zero hγ; let b := (s : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let a := (s : Matrix (Fin 2) (Fin 2) F) 0 0 - b * (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  have hcomm : s.val * γ.val = γ.val * s.val := congrArg Units.val hs; have h00 := congrFun (congrFun hcomm 0) 0; have h10 := congrFun (congrFun hcomm 1) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  refine ⟨a, b, Matrix.ext fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j <;> simp [a, b] <;> first | (field_simp [hc]; linear_combination h00) | exact (div_mul_cancel₀ _ hc).symm | (field_simp [hc]; linear_combination h10)

omit [IsTotallyReal F] in
private lemma quat_proj_testfn_inv (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (δ : D.Carrierˣ) :
    ∀ g₁ g₂, (genDoubleCoset D.diagEmb (D.K1Quat e 𝔫) (quatProjCentralizer D (D.K1Quat e 𝔫) δ)).r g₁ g₂ → φ (e.toMulEquiv (g₁⁻¹ * D.diagEmb δ * g₁)) = φ (e.toMulEquiv (g₂⁻¹ * D.diagEmb δ * g₂)) := by
  let K := D.K1Quat e 𝔫; let Z_D := D.centerUnitsIn K; rintro g₁ g₂ ⟨t, u, rfl⟩; let z : D.Carrierˣ := t.1⁻¹ * δ * t.1 * δ⁻¹
  have hz : z ∈ Z_D := (by have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ t.2 t.1⁻¹; rwa [show t.1⁻¹ * (t.1 * δ * t.1⁻¹ * δ⁻¹) * t.1⁻¹⁻¹ = z⁻¹ by simp [z]; group, Subgroup.inv_mem_iff] at h1)
  have htz : t.1⁻¹ * δ * t.1 = δ * z := by have hcomm : z * δ = δ * z := (by obtain ⟨⟨a, ha⟩, _⟩ := hz; rw [← ha]; exact Units.ext (Algebra.commutes a.val δ.val)); rw [← hcomm]; simp [z]
  have hdiag_z : g₁ * D.diagEmb z = D.diagEmb z * g₁ := by obtain ⟨⟨a, ha⟩, _⟩ := hz; apply Units.ext; simp only [Units.val_mul]; change (g₁ : D.AdelicRing) * (D.diagEmb z : D.AdelicRing) = (D.diagEmb z : D.AdelicRing) * (g₁ : D.AdelicRing); rw [show (D.diagEmb z : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) by rw [← ha]; ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap], Algebra.commutes]
  have heq : (D.diagEmb t.1 * g₁ * u.1)⁻¹ * D.diagEmb δ * (D.diagEmb t.1 * g₁ * u.1) = u.1⁻¹ * (g₁⁻¹ * D.diagEmb δ * g₁) * D.diagEmb z * u.1 := by rw [show (D.diagEmb t.1 * g₁ * u.1)⁻¹ * D.diagEmb δ * (D.diagEmb t.1 * g₁ * u.1) = u.1⁻¹ * (g₁⁻¹ * D.diagEmb (t.1⁻¹ * δ * t.1) * g₁) * u.1 by rw [map_mul, map_mul, map_inv]; group, htz, map_mul, show u.1⁻¹ * (g₁⁻¹ * (D.diagEmb δ * D.diagEmb z) * g₁) * u.1 = u.1⁻¹ * (g₁⁻¹ * D.diagEmb δ * (D.diagEmb z * g₁)) * u.1 by group, ← hdiag_z]; group
  have huK : e.toMulEquiv u.1 ∈ K1 𝔫 := u.2; have hzK : e.toMulEquiv (D.diagEmb z) ∈ K1 𝔫 := hz.2; conv_rhs => rw [heq, map_mul, hφ.2.1 _ huK, map_mul, hφ.2.1 _ hzK, map_mul, map_inv, hφ.1 _ ((K1 𝔫).inv_mem huK)]

private lemma centralizer_iso (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) :
    ∃ (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (θ : elemCentralizer δ ≃* elemCentralizer γ), e.toMulEquiv (D.diagEmb δ) = h₀⁻¹ * diagEmb γ * h₀ ∧ (∀ t : elemCentralizer δ, e.toMulEquiv (D.diagEmb t.1) = h₀⁻¹ * diagEmb (θ t).1 * h₀) ∧ (∀ t : elemCentralizer δ, t.1 ∈ D.centerUnitsIn (D.K1Quat e 𝔫) ↔ (θ t).1 ∈ gl2CenterUnitsIn 𝔫) := by
  let K := D.K1Quat e 𝔫; let Z_D := D.centerUnitsIn K; let Z_G := gl2CenterUnitsIn 𝔫; obtain ⟨h₀, hh₀⟩ := exists_adelic_conj_of_matching_trd_nrd D e hγ htr hnrd; have hnc := quat_not_center_of_ell hγ htr hnrd
  have hnrd_eq (a b : F) : (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • γ.val).det = D.nrd (a • (1 : D.Carrier) + b • δ.val) := by
    have hL : (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • γ.val).det = a ^ 2 + a * b * Matrix.trace γ.val + b ^ 2 * (γ.det : F) := (by simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.trace_fin_two]; simp; ring)
    rw [hL, show D.nrd (a • (1 : D.Carrier) + b • δ.val) = a ^ 2 + a * b * D.trd δ.val + b ^ 2 * D.nrd δ.val by simp [QuatAlg.nrd, quatNrd, QuatAlg.trd, quatTrd]; ring, htr, hnrd]
  have hmap (a b : F) (uD : D.Carrierˣ) (uG : GL (Fin 2) F) (huD : uD.val = a • 1 + b • δ.val) (huG : uG.val = a • 1 + b • γ.val) : e.toMulEquiv (D.diagEmb uD) = h₀⁻¹ * diagEmb uG * h₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_; change (Matrix.GeneralLinearGroup.map (New.evalAt v) (e.toMulEquiv (D.diagEmb uD))).val i j = (Matrix.GeneralLinearGroup.map (New.evalAt v) (h₀⁻¹ * diagEmb uG * h₀)).val i j; rw [e.map_evalAt v (D.diagEmb uD)]; let f_v := algebraMap F (New.LocField v)
    have hq_loc (q : D.Carrierˣ) : ((D.evalAt v (D.diagEmb q) : (D.atFinPlace v)ˣ) : D.atFinPlace v) = quatMap f_v q.val := QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v) (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v) (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v) (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v)
    have hqD : ((D.evalAt v (D.diagEmb uD) : (D.atFinPlace v)ˣ) : D.atFinPlace v) = f_v a • (1 : D.atFinPlace v) + f_v b • ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v) := (by rw [hq_loc uD, hq_loc δ, huD]; ext <;> simp [quatMap])
    let hv0 := Matrix.GeneralLinearGroup.map (New.evalAt v) h₀; let G_v := (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb γ)).val
    have hsplit_δ : (e.localSplit v) ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v) = hv0.inv * G_v * hv0.val := (by change (Units.map (e.localSplit v).toMonoidHom (D.evalAt v (D.diagEmb δ))).val = _; rw [← e.map_evalAt v (D.diagEmb δ), hh₀]; rfl)
    have hmap_eq (M : Matrix (Fin 2) (Fin 2) F) : M.map f_v = (M.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v) := Matrix.ext fun i' j' ↦ (FiniteAdeleRing.algebraMap_apply (𝓞 F) F (M i' j') v).symm
    have h_R : (Matrix.GeneralLinearGroup.map (New.evalAt v) (h₀⁻¹ * diagEmb uG * h₀)).val = hv0.inv * (f_v a • 1 + f_v b • G_v) * hv0.val := by
      have huG_v : (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb uG)).val = f_v a • 1 + f_v b • G_v := (by change (uG.val.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v) = f_v a • 1 + f_v b • (γ.val.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v); rw [← hmap_eq uG.val, ← hmap_eq γ.val, huG]; ext i' j'; simp [Matrix.one_apply]; split_ifs <;> simp)
      change hv0.inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb uG)).val * hv0.val = _; rw [huG_v]
    change ((e.localSplit v) ((D.evalAt v (D.diagEmb uD) : (D.atFinPlace v)ˣ) : D.atFinPlace v)) i j = _; rw [hqD, map_add, map_smul, map_smul, map_one, hsplit_δ, h_R]
    have hmat : f_v a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) + f_v b • (hv0.inv * G_v * hv0.val) = hv0.inv * (f_v a • 1 + f_v b • G_v) * hv0.val := by
      calc f_v a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) + f_v b • (hv0.inv * G_v * hv0.val) = f_v a • (hv0.inv * 1 * hv0.val) + f_v b • (hv0.inv * G_v * hv0.val) := by rw [mul_one, hv0.inv_val]
        _ = hv0.inv * (f_v a • 1 + f_v b • G_v) * hv0.val := by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hmat]
  have hD_inj : Function.Injective D.diagEmb := fun x y h ↦ Units.ext (by have h' : (D.diagEmb x : D.AdelicRing) = (D.diagEmb y : D.AdelicRing) := congrArg Units.val h; have hinj := algebraMap_finAdele_injective (F := F); refine QuaternionAlgebra.ext (hinj ?_) (hinj ?_) (hinj ?_) (hinj ?_) <;> first | (simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.re h') | (simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.imI h') | (simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.imJ h') | (simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.imK h'))
  have hG_inj : Function.Injective (diagEmb (F := F)) := fun x y h ↦ Units.ext (Matrix.ext fun i j ↦ algebraMap_finAdele_injective (F := F) (by simpa [diagEmb] using congrFun (congrFun (congrArg (fun u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) h) i) j))
  let mkG (t : elemCentralizer δ) : GL (Fin 2) F := let hsp := quat_centralizer_span D hnc t.2; have hnd : D.nrd t.1.val ≠ 0 := fun h0 ↦ (by have h1 : D.nrd (1 : D.Carrier) = 1 := map_one D.nrd; rw [← t.1.val_inv, map_mul, h0, zero_mul] at h1; exact one_ne_zero h1.symm); Matrix.GeneralLinearGroup.mk'' (hsp.choose • 1 + hsp.choose_spec.choose • γ.val) (isUnit_iff_ne_zero.mpr (by rw [hnrd_eq, ← hsp.choose_spec.choose_spec]; exact hnd))
  have hmkG_conj (t : elemCentralizer δ) : e.toMulEquiv (D.diagEmb t.1) = h₀⁻¹ * diagEmb (mkG t) * h₀ := let hsp := quat_centralizer_span D hnc t.2; hmap hsp.choose hsp.choose_spec.choose t.1 (mkG t) hsp.choose_spec.choose_spec rfl
  have hmkG_mem (t : elemCentralizer δ) : mkG t ∈ elemCentralizer γ := hG_inj (by have h := congrArg (fun x ↦ h₀ * e.toMulEquiv (D.diagEmb x) * h₀⁻¹) (t.2 : t.1 * δ = δ * t.1); simp only [map_mul, hmkG_conj, hh₀] at h; simpa [mul_assoc, map_mul] using h)
  let θ_hom : elemCentralizer δ →* elemCentralizer γ := { toFun t := ⟨mkG t, hmkG_mem t⟩, map_one' := Subtype.ext (hG_inj (mul_left_cancel (a := h₀⁻¹) (mul_right_cancel (b := h₀) (by have h := hmkG_conj 1; simp only [OneMemClass.coe_one, map_one] at h ⊢; rw [← h]; group)))), map_mul' t₁ t₂ := Subtype.ext (hG_inj (mul_left_cancel (a := h₀⁻¹) (mul_right_cancel (b := h₀) (by have h1 := hmkG_conj (t₁ * t₂); have h2 := hmkG_conj t₁; have h3 := hmkG_conj t₂; simp only [Subgroup.coe_mul, map_mul] at h1 ⊢; rw [h2, h3] at h1; rw [← h1]; group)))) }
  have hmkG_inj : Function.Injective mkG := fun t₁ t₂ h ↦ Subtype.ext (hD_inj (e.toMulEquiv.injective (by rw [hmkG_conj t₁, hmkG_conj t₂, h])))
  let θ : elemCentralizer δ ≃* elemCentralizer γ := MulEquiv.ofBijective θ_hom ⟨fun _ _ h ↦ hmkG_inj (congrArg Subtype.val h), fun s ↦ by
    obtain ⟨a, b, hs⟩ := gl2_centralizer_span hγ s.2; have hns : D.nrd (a • (1 : D.Carrier) + b • δ.val) ≠ 0 := (by rw [← hnrd_eq, ← hs]; exact s.1.det.ne_zero)
    have hmul_star : (a • (1 : D.Carrier) + b • δ.val) * star (a • (1 : D.Carrier) + b • δ.val) = (D.nrd (a • 1 + b • δ.val)) • 1 := (by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring); have hstar_mul : star (a • (1 : D.Carrier) + b • δ.val) * (a • (1 : D.Carrier) + b • δ.val) = (D.nrd (a • 1 + b • δ.val)) • 1 := (by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring)
    let t₀ : D.Carrierˣ := ⟨a • 1 + b • δ.val, (D.nrd (a • 1 + b • δ.val))⁻¹ • star (a • 1 + b • δ.val), by rw [Algebra.mul_smul_comm, hmul_star, smul_smul, inv_mul_cancel₀ hns, one_smul], by rw [Algebra.smul_mul_assoc, hstar_mul, smul_smul, inv_mul_cancel₀ hns, one_smul]⟩
    have ht₀ : t₀ ∈ elemCentralizer δ := Units.ext (by change (a • 1 + b • δ.val) * δ.val = δ.val * (a • 1 + b • δ.val); simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one])
    refine ⟨⟨t₀, ht₀⟩, Subtype.ext (hG_inj (mul_left_cancel (a := h₀⁻¹) (mul_right_cancel (b := h₀) (by change h₀⁻¹ * diagEmb (mkG ⟨t₀, ht₀⟩) * h₀ = h₀⁻¹ * diagEmb s.1 * h₀; rw [← hmkG_conj ⟨t₀, ht₀⟩, ← hmap a b t₀ s.1 rfl hs]))))⟩⟩
  have hθ_Z (t : elemCentralizer δ) : t.1 ∈ Z_D ↔ (θ t).1 ∈ Z_G := by
    let hsp := quat_centralizer_span D hnc t.2; let a := hsp.choose; let b := hsp.choose_spec.choose; have htv : t.1.val = a • 1 + b • δ.val := hsp.choose_spec.choose_spec; have hgv : ((θ t).1 : Matrix (Fin 2) (Fin 2) F) = a • 1 + b • γ.val := rfl
    constructor
    · rintro ⟨⟨c, hc⟩, htK⟩
      have hb0 : b = 0 := by by_contra hb; have hce : (c : F) • (1 : D.Carrier) = a • 1 + b • δ.val := (by rw [← htv, ← hc]; exact (Algebra.algebraMap_eq_smul_one (c : F)).symm); have h1 : b • δ.val = ((c : F) - a) • (1 : D.Carrier) := (by rw [sub_smul]; exact eq_sub_of_add_eq' hce.symm); have hδ : δ.val = (((c : F) - a) / b) • (1 : D.Carrier) := (by rw [show δ.val = b⁻¹ • (b • δ.val) by rw [smul_smul, inv_mul_cancel₀ hb, one_smul], h1, smul_smul, div_eq_inv_mul]); exact hnc ⟨Units.mk0 (((c : F) - a) / b) (fun h0 ↦ δ.ne_zero (by rw [hδ, h0, zero_smul])), Units.ext ((Algebra.algebraMap_eq_smul_one (((c : F) - a) / b)).trans hδ.symm)⟩
      have ha : a = c := (by have hre := congrArg QuaternionAlgebra.re htv; rw [← hc] at hre; simpa [QuatAlg.centerUnitsHom, hb0] using hre.symm); rw [show (θ t).1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c from Units.ext (by rw [hgv, hb0, ha, zero_smul, add_zero, Matrix.smul_one_eq_diagonal]; rfl)]; exact (adelicSplitIso_centerUnitsIn_iff D e 𝔫 c).mp ⟨⟨c, rfl⟩, hc ▸ htK⟩
    · rintro ⟨⟨c, hc⟩, hgK⟩
      have hb0 : b = 0 := (by have h10 := congrFun (congrFun hgv 1) 0; rw [← hc] at h10; simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero, zero_add] at h10; exact (mul_eq_zero.mp h10.symm).resolve_right (gl2_one_zero_ne_zero hγ))
      have ha : a = c := (by have h00 := congrFun (congrFun hgv 0) 0; rw [← hc] at h00; simpa [hb0] using h00.symm); rw [show t.1 = D.centerUnitsHom c from Units.ext (by rw [htv, hb0, ha, zero_smul, add_zero]; exact (Algebra.algebraMap_eq_smul_one (c : F)).symm)]; exact (adelicSplitIso_centerUnitsIn_iff D e 𝔫 c).mpr ⟨⟨c, rfl⟩, hc ▸ hgK⟩
  exact ⟨h₀, θ, hh₀, hmkG_conj, hθ_Z⟩

private lemma centralizer_transport (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) :
    (∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], Finite (↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb) ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf _)) ∧ Set.Finite {r : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)) | φ (r.out⁻¹ * diagEmb γ * r.out) ≠ 0} ∧ ∑' r : Quotient (genDoubleCoset D.diagEmb (D.K1Quat e 𝔫) (elemCentralizer δ)), (genStabCard D.diagEmb (D.K1Quat e 𝔫) (D.centerUnitsIn (D.K1Quat e 𝔫)) (elemCentralizer δ) r.out : ℂ)⁻¹ * φ (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) = ∑' r : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)), (genStabCard diagEmb (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer γ) r.out : ℂ)⁻¹ * φ (r.out⁻¹ * diagEmb γ * r.out) := by
  let K := D.K1Quat e 𝔫; let Z_D := D.centerUnitsIn K; let Z_G := gl2CenterUnitsIn 𝔫; obtain ⟨h₀, θ, hh₀, hθ_conj, hθ_Z⟩ := centralizer_iso D e 𝔫 hγ htr hnrd
  let Ψ : D.QuatAdelic ≃ GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := ⟨fun g ↦ h₀ * e.toMulEquiv g, fun x ↦ e.toMulEquiv.symm (h₀⁻¹ * x), fun g ↦ by simp, fun x ↦ by simp⟩
  have hΨ_rel (g₁ g₂ : D.QuatAdelic) : (genDoubleCoset D.diagEmb K (elemCentralizer δ)).r g₁ g₂ ↔ (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)).r (Ψ g₁) (Ψ g₂) := ⟨fun ⟨t, u, h⟩ ↦ ⟨θ t, ⟨e.toMulEquiv u.1, u.2⟩, by dsimp [Ψ]; rw [h, map_mul, map_mul, hθ_conj t]; group⟩, fun ⟨s, u, h⟩ ↦
    let hu' : e.toMulEquiv.symm u.1 ∈ K := by change e.toMulEquiv (e.toMulEquiv.symm u.1) ∈ K1 𝔫; simp only [MulEquiv.apply_symm_apply]; exact u.2
    ⟨θ.symm s, ⟨e.toMulEquiv.symm u.1, hu'⟩, e.toMulEquiv.injective (mul_left_cancel (a := h₀) (by have hconj_symm : e.toMulEquiv (D.diagEmb (θ.symm s).1) = h₀⁻¹ * diagEmb s.1 * h₀ := (by rw [hθ_conj (θ.symm s), θ.apply_symm_apply]); calc h₀ * e.toMulEquiv g₂ = diagEmb s.1 * (h₀ * e.toMulEquiv g₁) * u.1 := h
      _ = h₀ * e.toMulEquiv (D.diagEmb (θ.symm s).1 * g₁ * e.toMulEquiv.symm u.1) := by simp only [map_mul, hconj_symm, MulEquiv.apply_symm_apply]; group))⟩⟩
  let eQuot : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ)) ≃ Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)) := { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (Ψ g)) fun _ _ h ↦ Quotient.sound ((hΨ_rel _ _).mp h), invFun := Quotient.lift (fun x ↦ Quotient.mk _ (Ψ.symm x)) fun _ _ h ↦ Quotient.sound ((hΨ_rel _ _).mpr (by simpa using h)), left_inv a := Quotient.inductionOn a fun g ↦ by dsimp; rw [Ψ.symm_apply_apply], right_inv b := Quotient.inductionOn b fun x ↦ by dsimp; rw [Ψ.apply_symm_apply] }
  have hS_mem (g : D.QuatAdelic) (t : elemCentralizer δ) : t.1 ∈ elemCentralizer δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb ↔ (θ t).1 ∈ elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj (Ψ g)).toMonoidHom).comap diagEmb :=
    and_congr ⟨fun _ ↦ (θ t).2, fun _ ↦ t.2⟩ ⟨fun ⟨k, hk, hkg⟩ ↦ ⟨e.toMulEquiv k, hk, by have hk' : D.diagEmb t.1 = g * k * g⁻¹ := hkg.symm; have hconj := congrArg e.toMulEquiv hk'; rw [hθ_conj t, map_mul, map_mul, map_inv] at hconj; change (Ψ g) * e.toMulEquiv k * (Ψ g)⁻¹ = diagEmb (θ t).1; rw [show (Ψ g) * e.toMulEquiv k * (Ψ g)⁻¹ = h₀ * (e.toMulEquiv g * e.toMulEquiv k * (e.toMulEquiv g)⁻¹) * h₀⁻¹ by dsimp [Ψ]; group, ← hconj]; group⟩,
      fun ⟨k, hk, hkg⟩ ↦ let hk' : e.toMulEquiv.symm k ∈ K := (by change e.toMulEquiv (e.toMulEquiv.symm k) ∈ K1 𝔫; simp only [MulEquiv.apply_symm_apply]; exact hk); ⟨e.toMulEquiv.symm k, hk', e.toMulEquiv.injective (by have hk'' : diagEmb (θ t).1 = (Ψ g) * k * (Ψ g)⁻¹ := hkg.symm; change e.toMulEquiv (g * e.toMulEquiv.symm k * g⁻¹) = e.toMulEquiv (D.diagEmb t.1); rw [hθ_conj t, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, show e.toMulEquiv g * k * (e.toMulEquiv g)⁻¹ = h₀⁻¹ * ((Ψ g) * k * (Ψ g)⁻¹) * h₀ by dsimp [Ψ]; group, ← hk''])⟩⟩
  let eStab (g : D.QuatAdelic) : (↥(elemCentralizer δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸ Z_D.subgroupOf _) ≃ (↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj (Ψ g)).toMonoidHom).comap diagEmb) ⧸ Z_G.subgroupOf _) :=
    Equiv.ofBijective (Quotient.liftOn' · (fun t ↦ QuotientGroup.mk ⟨(θ ⟨t.1, t.2.1⟩).1, (hS_mem g ⟨t.1, t.2.1⟩).mp t.2⟩) fun t₁ t₂ h ↦ QuotientGroup.eq.mpr (by have ht : t₁⁻¹ * t₂ ∈ Z_D.subgroupOf _ := QuotientGroup.leftRel_apply.mp h; have hmul : (θ (⟨t₁.1, t₁.2.1⟩⁻¹ * ⟨t₂.1, t₂.2.1⟩)).1 = (θ ⟨t₁.1, t₁.2.1⟩).1⁻¹ * (θ ⟨t₂.1, t₂.2.1⟩).1 := (by rw [map_mul, map_inv]; rfl); change (θ ⟨t₁.1, t₁.2.1⟩).1⁻¹ * (θ ⟨t₂.1, t₂.2.1⟩).1 ∈ Z_G; rw [← hmul]; exact (hθ_Z _).mp ht))
      ⟨fun a b h ↦ by induction a using Quotient.inductionOn' with | h t₁ => induction b using Quotient.inductionOn' with | h t₂ => change (QuotientGroup.mk ⟨(θ ⟨t₁.1, t₁.2.1⟩).1, (hS_mem g ⟨t₁.1, t₁.2.1⟩).mp t₁.2⟩ : ↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj (Ψ g)).toMonoidHom).comap diagEmb) ⧸ Z_G.subgroupOf _) = QuotientGroup.mk ⟨(θ ⟨t₂.1, t₂.2.1⟩).1, (hS_mem g ⟨t₂.1, t₂.2.1⟩).mp t₂.2⟩ at h; apply QuotientGroup.eq.mpr; have hG := QuotientGroup.eq.mp h; have hmul : (θ (⟨t₁.1, t₁.2.1⟩⁻¹ * ⟨t₂.1, t₂.2.1⟩)).1 = (θ ⟨t₁.1, t₁.2.1⟩).1⁻¹ * (θ ⟨t₂.1, t₂.2.1⟩).1 := (by rw [map_mul, map_inv]; rfl); change (t₁.1⁻¹ * t₂.1) ∈ Z_D; exact (hθ_Z _).mpr (by rw [hmul]; exact hG),
       fun b ↦ by induction b using Quotient.inductionOn' with | h s => let t := θ.symm ⟨s.1, s.2.1⟩; refine ⟨QuotientGroup.mk ⟨t.1, (hS_mem g t).mpr (by simpa [t, θ.apply_symm_apply] using s.2)⟩, QuotientGroup.eq.mpr (by change (θ t).1⁻¹ * s.1 ∈ Z_G; rw [show (θ t).1 = s.1 from (by dsimp [t]; rw [θ.apply_symm_apply]), inv_mul_cancel]; exact Z_G.one_mem)⟩⟩
  have hfin_G : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], Finite (↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb) ⧸ Z_G.subgroupOf _) := fun g ↦ by have _ := finite_quat_toroidal_stab D hdef e 𝔫 δ (Ψ.symm g); have h := Finite.of_equiv _ (eStab (Ψ.symm g)); rwa [Ψ.apply_symm_apply] at h
  have hZ_G_conj : ∀ q ∈ elemCentralizer γ, ∀ z ∈ Z_G, q * z * q⁻¹ ∈ Z_G := fun q _ z ⟨⟨a, ha⟩, hK⟩ ↦ by have hcomm : q * z = z * q := (by rw [← ha]; exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])); rw [hcomm, mul_inv_cancel_right]; exact ⟨⟨a, ha⟩, hK⟩
  have heQuot_out (r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ))) : eQuot r = Quotient.mk (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)) (Ψ r.out) := by (conv_lhs => rw [← Quotient.out_eq r]); rfl
  have hstab_eq (r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ))) : genStabCard D.diagEmb K Z_D (elemCentralizer δ) r.out = genStabCard diagEmb (K1 𝔫) Z_G (elemCentralizer γ) (eQuot r).out := by rw [← genStabCard_eq_of_equiv diagEmb (K1 𝔫) Z_G (elemCentralizer γ) hZ_G_conj (Quotient.exact ((heQuot_out r).symm.trans (Quotient.out_eq (eQuot r)).symm))]; exact Nat.card_congr (eStab r.out)
  have hval_eq (r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ))) : φ (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) = φ ((eQuot r).out⁻¹ * diagEmb γ * (eQuot r).out) := by
    obtain ⟨s, u, hs⟩ := Quotient.exact ((heQuot_out r).symm.trans (Quotient.out_eq (eQuot r)).symm); have hs_comm : diagEmb s.1 * diagEmb γ = diagEmb γ * diagEmb s.1 := (by rw [← map_mul, ← map_mul, s.2])
    have heq : (eQuot r).out⁻¹ * diagEmb γ * (eQuot r).out = u.1⁻¹ * (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) * u.1 := by have hsγ : (diagEmb s.1)⁻¹ * diagEmb γ * diagEmb s.1 = diagEmb γ := (by rw [mul_assoc, ← hs_comm, ← mul_assoc, inv_mul_cancel, one_mul]); rw [hs, show (diagEmb s.1 * Ψ r.out * u.1)⁻¹ * diagEmb γ * (diagEmb s.1 * Ψ r.out * u.1) = u.1⁻¹ * ((e.toMulEquiv r.out)⁻¹ * (h₀⁻¹ * ((diagEmb s.1)⁻¹ * diagEmb γ * diagEmb s.1) * h₀) * e.toMulEquiv r.out) * u.1 by dsimp [Ψ]; group, hsγ, ← hh₀, map_mul, map_mul, map_inv]
    rw [heq, hφ.2.1 u.1 u.2, hφ.1 u.1⁻¹ ((K1 𝔫).inv_mem u.2)]
  have hfin_TD := (proj_doubleCoset_finite_iff D.diagEmb K (quatProjCentralizer D K δ) (elemCentralizer δ) (fun t ht ↦ by show t * δ * t⁻¹ * δ⁻¹ ∈ Z_D; rw [show t * δ = δ * t from ht]; simp) (centralizer_index_eq D hdef e 𝔫 hγ htr hnrd).2.1 _ (quat_proj_testfn_inv D e 𝔫 hφ δ)).mp (finite_quat_ell_support D hdef e 𝔫 hφ δ)
  have hfin_TG : Set.Finite {r : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)) | φ (r.out⁻¹ * diagEmb γ * r.out) ≠ 0} := (hfin_TD.image eQuot).subset fun r hr ↦ ⟨eQuot.symm r, by show φ (e.toMulEquiv ((eQuot.symm r).out⁻¹ * D.diagEmb δ * (eQuot.symm r).out)) ≠ 0; rwa [hval_eq (eQuot.symm r), eQuot.apply_symm_apply], eQuot.apply_symm_apply r⟩
  exact ⟨hfin_G, hfin_TG, by rw [← Equiv.tsum_eq eQuot]; exact tsum_congr fun r ↦ by rw [hstab_eq r, hval_eq r]⟩

/-- Finite-adelic orbital integral equality for matching elliptic `(δ, γ)` along `e : AdelicSplitIso D`
(via index `d = [T^{proj} : T] ∈ {1, 2}` unfolding to the commutative torus `T = F(γ)ˣ ≅ F(δ)ˣ`). -/
theorem finite_adelic_orbital_eq_of_matching (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) :
    ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔫 γ), ((gl2EllStabCard 𝔫 γ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * diagEmb γ * q.out) =
    ∑' q : Quotient (quatEllDoubleCosetSetoid D (D.K1Quat e 𝔫) δ), ((quatEllStabCard D (D.K1Quat e 𝔫) δ q.out : ℂ)⁻¹) * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out)) := by
  let K := D.K1Quat e 𝔫; let Z_D := D.centerUnitsIn K; let Z_G := gl2CenterUnitsIn 𝔫; obtain ⟨hfinG_idx, hfinD_idx, hcard_eq, hcard_pos⟩ := centralizer_index_eq D hdef e 𝔫 hγ htr hnrd; obtain ⟨hfin_TG, hsupp_TG, htsum_T⟩ := centralizer_transport D hdef e 𝔫 hφ hγ htr hnrd
  have hZ_D_conj : ∀ p ∈ quatProjCentralizer D K δ, ∀ z ∈ Z_D, p * z * p⁻¹ ∈ Z_D := fun p _ z ⟨⟨a, ha⟩, hK⟩ ↦ by have hc : p * z = z * p := (by rw [← ha]; exact Units.ext (Algebra.commutes a.val p.val).symm); rw [hc, mul_inv_cancel_right]; exact ⟨⟨a, ha⟩, hK⟩
  have hZ_G_conj : ∀ p ∈ gl2ProjCentralizer 𝔫 γ, ∀ z ∈ Z_G, p * z * p⁻¹ ∈ Z_G := fun p _ z ⟨⟨a, ha⟩, hK⟩ ↦ by have hc : p * z = z * p := (by rw [← ha]; exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])); rw [hc, mul_inv_cancel_right]; exact ⟨⟨a, ha⟩, hK⟩
  have hfG_inv : ∀ g₁ g₂, (genDoubleCoset diagEmb (K1 𝔫) (gl2ProjCentralizer 𝔫 γ)).r g₁ g₂ → φ (g₁⁻¹ * diagEmb γ * g₁) = φ (g₂⁻¹ * diagEmb γ * g₂) := by
    rintro g₁ g₂ ⟨t, u, rfl⟩; let z : GL (Fin 2) F := t.1⁻¹ * γ * t.1 * γ⁻¹
    have hz : z ∈ Z_G := (by have h1 := (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ t.2 t.1⁻¹; rwa [show t.1⁻¹ * (t.1 * γ * t.1⁻¹ * γ⁻¹) * t.1⁻¹⁻¹ = z⁻¹ by simp [z]; group, Subgroup.inv_mem_iff] at h1)
    have htz : t.1⁻¹ * γ * t.1 = γ * z := by have hcomm : z * γ = γ * z := (by obtain ⟨⟨a, ha⟩, _⟩ := hz; rw [← ha]; exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])); rw [← hcomm]; simp [z]
    have hdiag_z : g₁ * diagEmb z = diagEmb z * g₁ := (by obtain ⟨⟨a, ha⟩, _⟩ := hz; rw [← ha]; apply Units.ext; ext i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
    have heq : (diagEmb t.1 * g₁ * u.1)⁻¹ * diagEmb γ * (diagEmb t.1 * g₁ * u.1) = u.1⁻¹ * (g₁⁻¹ * diagEmb γ * g₁) * diagEmb z * u.1 := by rw [show (diagEmb t.1 * g₁ * u.1)⁻¹ * diagEmb γ * (diagEmb t.1 * g₁ * u.1) = u.1⁻¹ * (g₁⁻¹ * diagEmb (t.1⁻¹ * γ * t.1) * g₁) * u.1 by rw [map_mul, map_mul, map_inv]; group, htz, map_mul, show u.1⁻¹ * (g₁⁻¹ * (diagEmb γ * diagEmb z) * g₁) * u.1 = u.1⁻¹ * (g₁⁻¹ * diagEmb γ * (diagEmb z * g₁)) * u.1 by group, ← hdiag_z]; group
    conv_rhs => rw [heq, hφ.2.1 u.1 u.2, hφ.2.1 _ hz.2, hφ.1 u.1⁻¹ ((K1 𝔫).inv_mem u.2)]
  have hsupp_G : Set.Finite {q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (gl2ProjCentralizer 𝔫 γ)) | φ (q.out⁻¹ * diagEmb γ * q.out) ≠ 0} := (proj_doubleCoset_finite_iff diagEmb (K1 𝔫) (gl2ProjCentralizer 𝔫 γ) (elemCentralizer γ) (fun t ht ↦ by show t * γ * t⁻¹ * γ⁻¹ ∈ Z_G; rw [show t * γ = γ * t from ht]; simp) hfinG_idx _ hfG_inv).mpr hsupp_TG
  have hUnfG := unfold_proj_orbital_sum diagEmb (K1 𝔫) Z_G (gl2ProjCentralizer 𝔫 γ) (elemCentralizer γ) (fun z ⟨⟨a, ha⟩, _⟩ ↦ by rw [← ha]; exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])) (fun t ht ↦ by show t * γ * t⁻¹ * γ⁻¹ ∈ Z_G; rw [show t * γ = γ * t from ht]; simp) hZ_G_conj hfinG_idx hfin_TG _ hfG_inv hsupp_G
  have hUnfD := unfold_proj_orbital_sum D.diagEmb K Z_D (quatProjCentralizer D K δ) (elemCentralizer δ) (fun z ⟨⟨a, ha⟩, _⟩ ↦ by rw [← ha]; exact Units.ext (Algebra.commutes a.val δ.val)) (fun t ht ↦ by show t * δ * t⁻¹ * δ⁻¹ ∈ Z_D; rw [show t * δ = δ * t from ht]; simp) hZ_D_conj hfinD_idx (finite_quat_toroidal_stab D hdef e 𝔫 δ) _ (quat_proj_testfn_inv D e 𝔫 hφ δ) (finite_quat_ell_support D hdef e 𝔫 hφ δ)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne' : (Nat.card (quatProjCentralizer D K δ ⧸ (elemCentralizer δ).subgroupOf (quatProjCentralizer D K δ)) : ℂ) ≠ 0) (by change _ * ∑' q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (gl2ProjCentralizer 𝔫 γ)), (genStabCard diagEmb (K1 𝔫) Z_G (gl2ProjCentralizer 𝔫 γ) q.out : ℂ)⁻¹ * φ (q.out⁻¹ * diagEmb γ * q.out) = _ * ∑' q : Quotient (genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ)), (genStabCard D.diagEmb K Z_D (quatProjCentralizer D K δ) q.out : ℂ)⁻¹ * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out)); rw [← hcard_eq, hUnfG, hcard_eq, hUnfD, htsum_T])

end Lib.HilbertGalois
