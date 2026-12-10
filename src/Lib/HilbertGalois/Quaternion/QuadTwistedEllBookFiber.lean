module

public import Lib.HilbertGalois.Quaternion.QuadTwistedEllBookSign
import Lib.HilbertGalois.Quaternion.QuadTwistedEllSign
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedStabFinite
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Lib.Speed

/-!
# Fiber summation and twisted-conjugation invariance for elliptic orbital sums

Helpers for `QuadTwistedEllOrientations`:
* `quadEll_fib_sum`: sums the `2^g` orientation signs over a fixed `QuadPTGroup`-orbit in
  `GL₂(𝔸f_{F₀}) / K₁(𝔫₀)`.
* `quadTwisted_doubleCoset_conj_tsum`: invariance of the twisted elliptic double-coset sum under
  twisted conjugation `γ₀ ↦ t₀ γ₀ σ(t₀)⁻¹`.
* `ellAngle_sigma_mul_eq_base`: identification of `ellAngle (σ(γ₁) γ₁) (quadPlaceSection F d τ)`
  with `ellAngle δ_F τ`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
variable [NumberField.IsTotallyReal F]

lemma quadEll_fib_sum
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {γ₁ : GL (Fin 2) (quadExtField F d)} (hγ₁ : IsQuadTwistedElliptic F d γ₁)
    (B : (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)) → ℂ)
    (hB_inv : ∀ (t : QuadPTGroup F d 𝔫 γ₁) q, B (t • q) = B q)
    (o_G : MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁)
      (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫))) :
    let PT := QuadPTGroup F d 𝔫 γ₁
    let E := SignVec F
    let G_K := GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)
    let N' := quadSigmaGL2 F d γ₁ * γ₁
    let A (ε : E) : ℂ := ∏ τ : InfinitePlace F, ellOrbital1D k
      (((ε τ : ℤ) : ℝ) * ellOrientSign N' (quadPlaceSection F d τ) *
        ellAngle N' (quadPlaceSection F d τ))
    let π : MulAction.orbitRel.Quotient PT (E × G_K) → MulAction.orbitRel.Quotient PT G_K :=
      Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩
    (∑' f : {o_X // π o_X = o_G},
        (Nat.card (MulAction.stabilizer PT f.1.out) : ℂ)⁻¹ * (B f.1.out.2 * A f.1.out.1)) =
      ((Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out) * ∑ ε : E, A ε := by
  intro PT E G_K N' A π
  have hA_inv (t : PT) (ε : E) : A (t • ε) = A ε := by
    obtain ⟨t, rfl⟩ : ∃ t', QuadPTGroup.mk F t' = t := ⟨_, QuadPTGroup.mk_out F t⟩
    exact quadArchProd_sign_conj_centralizer F h2 hσ hk 𝔫 hZ₀ hγ₁ t.2 ε
  let q₀ := o_G.out; let H := MulAction.stabilizer PT q₀
  have hH_fin : Finite H := Nat.finite_of_card_ne_zero (by
    change Nat.card (MulAction.stabilizer PT q₀) ≠ 0
    rw [← QuotientGroup.out_eq' q₀, stabilizer_quadPT_coset_card]
    exact quadTwistedEllStabCard_ne_zero F hσ 𝔫 hγ₁ q₀.out)
  have : Fintype H := Fintype.ofFinite H
  let e_fib : MulAction.orbitRel.Quotient H E ≃ {o_X // π o_X = o_G} :=
    Equiv.ofBijective
      (Quotient.lift (fun ε : E ↦ (⟨Quotient.mk _ (ε, q₀), Quotient.out_eq o_G⟩ :
          {o_X // π o_X = o_G}))
        fun ε₁ ε₂ ⟨h, hh⟩ ↦ Subtype.ext <| Quotient.sound ⟨h.1, Prod.ext hh h.2⟩)
      ⟨fun a₁ a₂ h ↦ Quotient.inductionOn₂ a₁ a₂ (fun ε₁ ε₂ h ↦ by
          obtain ⟨t, ht⟩ := Quotient.exact (Subtype.ext_iff.mp h)
          exact Quotient.sound ⟨⟨t, (Prod.ext_iff.mp ht).2⟩, (Prod.ext_iff.mp ht).1⟩) h,
        fun ⟨o_X, ho_X⟩ ↦ by
          induction o_X using Quotient.inductionOn with
          | h p =>
            obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp
              (Quotient.exact ((Quotient.out_eq o_G).trans ho_X.symm))
            refine ⟨Quotient.mk _ (t • p.1), Subtype.ext <| Quotient.sound ⟨t, Prod.ext rfl ht⟩⟩⟩
  rw [← e_fib.tsum_eq]
  have h_term (e_H : MulAction.orbitRel.Quotient H E) :
      (Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) : ℂ)⁻¹ *
          (B (e_fib e_H).1.out.2 * A (e_fib e_H).1.out.1) =
        (Nat.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ * B q₀ * A e_H.out := by
    let ε := e_H.out
    have horb : (e_fib e_H).1.out ∈ MulAction.orbit PT (ε, q₀) :=
      Quotient.exact ((Quotient.out_eq (e_fib e_H).1).trans (by rw [← Quotient.out_eq e_H]; rfl))
    obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp horb
    have hcard : Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) =
        Nat.card (MulAction.stabilizer H ε) := by
      rw [← stabilizer_conj_card horb]
      exact (Nat.card_congr (Equiv.ofBijective (fun s : MulAction.stabilizer H ε ↦
        (⟨s.1.1, by rw [MulAction.mem_stabilizer_iff, Prod.smul_mk]; exact Prod.ext s.2 s.1.2⟩ :
          MulAction.stabilizer PT (ε, q₀)))
        ⟨fun a b h ↦ by rcases a with ⟨⟨a, ha1⟩, ha2⟩; rcases b with ⟨⟨b, hb1⟩, hb2⟩
                        cases congrArg Subtype.val h; rfl,
         fun ⟨t, ht⟩ ↦ ⟨⟨⟨t, (Prod.ext_iff.mp ht).2⟩, (Prod.ext_iff.mp ht).1⟩, rfl⟩⟩)).symm
    rw [hcard, ← ht, Prod.smul_mk, hB_inv, hA_inv, mul_assoc]
  simp_rw [h_term, tsum_fintype]
  have h_orb_stab (e_H : MulAction.orbitRel.Quotient H E) :
      (Nat.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ * B q₀ * A e_H.out =
        (Nat.card H : ℂ)⁻¹ * B q₀ * ∑ x : MulAction.orbit H e_H.out, A x.1 := by
    have hsum_orb : (∑ x : MulAction.orbit H e_H.out, A x.1) =
        (Fintype.card (MulAction.orbit H e_H.out) : ℂ) * A e_H.out := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun ⟨_, h, rfl⟩ _ ↦ hA_inv h.1 e_H.out
    have hc1 : (Fintype.card (MulAction.orbit H e_H.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨e_H.out, MulAction.mem_orbit_self _⟩⟩).ne'
    have hc2 : (Nat.card (MulAction.stabilizer H e_H.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hc3 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hsum_orb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcast : (Fintype.card (MulAction.orbit H e_H.out) : ℂ) *
        (Fintype.card (MulAction.stabilizer H e_H.out) : ℂ) = (Fintype.card H : ℂ) := by
      exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group H e_H.out
    have hinv : (Fintype.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ =
        (Fintype.card H : ℂ)⁻¹ * (Fintype.card (MulAction.orbit H e_H.out) : ℂ) := by
      rw [← hcast]; field_simp [hc1, hc2, hc3]
    rw [hinv]; ring
  simp_rw [h_orb_stab, ← Finset.mul_sum]
  let e_part : (Σ e_H : MulAction.orbitRel.Quotient H E, MulAction.orbit H e_H.out) ≃ E :=
    { toFun := fun p ↦ p.2.1
      invFun := fun ε ↦ ⟨Quotient.mk _ ε, ⟨ε, by
        obtain ⟨h, hh⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H E) ε))
        dsimp only at hh; exact ⟨h⁻¹, by dsimp only; rw [← hh, inv_smul_smul]⟩⟩⟩
      left_inv := fun ⟨e_H, ⟨ε, hε⟩⟩ ↦ by
        have heq : Quotient.mk (MulAction.orbitRel H E) ε = e_H :=
          (Quotient.out_eq e_H) ▸ Quotient.sound hε
        subst heq; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_sigma']; congr 1
  exact Fintype.sum_equiv e_part (fun p ↦ A p.2.1) A fun _ ↦ rfl

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)] in
lemma quadTwisted_doubleCoset_conj_tsum (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (t₀ γ₀ : GL (Fin 2) (quadExtField F d)) :
    let γ₁ := t₀ * γ₀ * (quadSigmaGL2 F d t₀)⁻¹
    (∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁),
      ((quadTwistedEllStabCard F d 𝔫 γ₁ q.out : ℂ)⁻¹) *
        φ (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out)) =
    ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₀),
      ((quadTwistedEllStabCard F d 𝔫 γ₀ q.out : ℂ)⁻¹) *
        φ (q.out⁻¹ * diagEmb γ₀ * quadSigmaGL2Adele F d q.out) := by
  intro γ₁
  have hT_iff (t : GL (Fin 2) (quadExtField F d)) :
      t ∈ quadTwistedProjCentralizer F d 𝔫 γ₀ ↔
        t₀ * t * t₀⁻¹ ∈ quadTwistedProjCentralizer F d 𝔫 γ₁ := by
    change t * γ₀ * (quadSigmaGL2 F d t)⁻¹ * γ₀⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) ↔
      (t₀ * t * t₀⁻¹) * γ₁ * (quadSigmaGL2 F d (t₀ * t * t₀⁻¹))⁻¹ * γ₁⁻¹ ∈
        gl2CenterUnitsIn (quadExtLevel F d 𝔫)
    rw [show (t₀ * t * t₀⁻¹) * γ₁ * (quadSigmaGL2 F d (t₀ * t * t₀⁻¹))⁻¹ * γ₁⁻¹ =
        t₀ * (t * γ₀ * (quadSigmaGL2 F d t)⁻¹ * γ₀⁻¹) * t₀⁻¹ by
      simp only [γ₁, map_mul, map_inv]; group]
    exact ⟨fun h ↦ (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ h t₀,
      fun h ↦ by simpa [mul_assoc] using
        (instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem _ h t₀⁻¹⟩
  let e_dc : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₀) ≃
      Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (diagEmb t₀ * g)) fun g₁ g₂ ⟨t, u, hu⟩ ↦
        Quotient.sound ⟨⟨t₀ * t.1 * t₀⁻¹, (hT_iff t.1).mp t.2⟩, u, by
          rw [hu]; simp only [map_mul, map_inv]; group⟩
      invFun := Quotient.lift (fun g ↦ Quotient.mk _ ((diagEmb t₀)⁻¹ * g)) fun g₁ g₂ ⟨t, u, hu⟩ ↦
        Quotient.sound ⟨⟨t₀⁻¹ * t.1 * t₀, (hT_iff _).mpr (by
          rw [show t₀ * (t₀⁻¹ * t.1 * t₀) * t₀⁻¹ = t.1 by group]; exact t.2)⟩, u, by
          rw [hu]; simp only [map_mul, map_inv]; group⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun g ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun g ↦ by simp }
  have hcard_eq (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
      quadTwistedEllStabCard F d 𝔫 γ₁ (diagEmb t₀ * g) = quadTwistedEllStabCard F d 𝔫 γ₀ g := by
    let S₀ : Subgroup (GL (Fin 2) (quadExtField F d)) :=
      quadTwistedProjCentralizer F d 𝔫 γ₀ ⊓
        ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj g).toMonoidHom).comap diagEmb
    let S₁ : Subgroup (GL (Fin 2) (quadExtField F d)) :=
      quadTwistedProjCentralizer F d 𝔫 γ₁ ⊓
        ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj (diagEmb t₀ * g)).toMonoidHom).comap diagEmb
    have hS_mem (t : S₀) : t₀ * t.1 * t₀⁻¹ ∈ S₁ := by
      refine ⟨(hT_iff t.1).mp t.2.1, ?_⟩
      obtain ⟨u, hu, hu_eq⟩ := t.2.2
      refine ⟨u, hu, ?_⟩
      have h1 : g * u * g⁻¹ = diagEmb t.1 := hu_eq
      change (diagEmb t₀ * g) * u * (diagEmb t₀ * g)⁻¹ = diagEmb (t₀ * t.1 * t₀⁻¹)
      simp only [map_mul, map_inv]
      rw [show (diagEmb t₀ * g) * u * (diagEmb t₀ * g)⁻¹ =
          diagEmb t₀ * (g * u * g⁻¹) * (diagEmb t₀)⁻¹ by group, h1]
    have hS_inv (t : S₁) : t₀⁻¹ * t.1 * t₀ ∈ S₀ := by
      refine ⟨(hT_iff _).mpr (by
        rw [show t₀ * (t₀⁻¹ * t.1 * t₀) * t₀⁻¹ = t.1 by group]; exact t.2.1), ?_⟩
      obtain ⟨u, hu, hu_eq⟩ := t.2.2
      refine ⟨u, hu, ?_⟩
      have h1 : (diagEmb t₀ * g) * u * (diagEmb t₀ * g)⁻¹ = diagEmb t.1 := hu_eq
      change g * u * g⁻¹ = diagEmb (t₀⁻¹ * t.1 * t₀)
      simp only [map_mul, map_inv, ← h1]; group
    let φ₀ : S₀ →* (S₁ ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf S₁) :=
      { toFun := fun t ↦ QuotientGroup.mk (⟨t₀ * t.1 * t₀⁻¹, hS_mem t⟩ : S₁)
        map_one' := by
          change QuotientGroup.mk (⟨t₀ * 1 * t₀⁻¹, hS_mem 1⟩ : S₁) = 1
          rw [show (⟨t₀ * 1 * t₀⁻¹, hS_mem 1⟩ : S₁) = 1 from Subtype.ext (by simp)]
          rfl
        map_mul' := fun a b ↦ by
          change QuotientGroup.mk (⟨t₀ * (a.1 * b.1) * t₀⁻¹, hS_mem (a * b)⟩ : S₁) =
            QuotientGroup.mk (⟨t₀ * a.1 * t₀⁻¹, hS_mem a⟩ : S₁) *
              QuotientGroup.mk (⟨t₀ * b.1 * t₀⁻¹, hS_mem b⟩ : S₁)
          rw [← QuotientGroup.mk_mul]
          congr 1; apply Subtype.ext
          change t₀ * (a.1 * b.1) * t₀⁻¹ = (t₀ * a.1 * t₀⁻¹) * (t₀ * b.1 * t₀⁻¹); group }
    let φ₁ : S₁ →* (S₀ ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf S₀) :=
      { toFun := fun t ↦ QuotientGroup.mk (⟨t₀⁻¹ * t.1 * t₀, hS_inv t⟩ : S₀)
        map_one' := by
          change QuotientGroup.mk (⟨t₀⁻¹ * 1 * t₀, hS_inv 1⟩ : S₀) = 1
          rw [show (⟨t₀⁻¹ * 1 * t₀, hS_inv 1⟩ : S₀) = 1 from Subtype.ext (by simp)]
          rfl
        map_mul' := fun a b ↦ by
          change QuotientGroup.mk (⟨t₀⁻¹ * (a.1 * b.1) * t₀, hS_inv (a * b)⟩ : S₀) =
            QuotientGroup.mk (⟨t₀⁻¹ * a.1 * t₀, hS_inv a⟩ : S₀) *
              QuotientGroup.mk (⟨t₀⁻¹ * b.1 * t₀, hS_inv b⟩ : S₀)
          rw [← QuotientGroup.mk_mul]
          congr 1; apply Subtype.ext
          change t₀⁻¹ * (a.1 * b.1) * t₀ = (t₀⁻¹ * a.1 * t₀) * (t₀⁻¹ * b.1 * t₀); group }
    let eQ : (S₀ ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf S₀) ≃
        (S₁ ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf S₁) :=
      { toFun := QuotientGroup.lift _ φ₀ fun t ht ↦ (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.mem_subgroupOf.mpr ((instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem
            _ (Subgroup.mem_subgroupOf.mp ht) t₀))
        invFun := QuotientGroup.lift _ φ₁ fun t ht ↦ (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.mem_subgroupOf.mpr ((instNormal_gl2CenterUnitsIn (quadExtLevel F d 𝔫)).conj_mem
            _ (Subgroup.mem_subgroupOf.mp ht) t₀⁻¹))
        left_inv := fun x ↦ QuotientGroup.induction_on x fun t ↦ by
          change QuotientGroup.mk _ = QuotientGroup.mk t
          congr 1; apply Subtype.ext; change t₀⁻¹ * (t₀ * t.1 * t₀⁻¹) * t₀ = t.1; group
        right_inv := fun x ↦ QuotientGroup.induction_on x fun t ↦ by
          change QuotientGroup.mk _ = QuotientGroup.mk t
          congr 1; apply Subtype.ext; change t₀ * (t₀⁻¹ * t.1 * t₀) * t₀⁻¹ = t.1; group }
    exact (Nat.card_congr eQ).symm
  rw [← e_dc.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hrel : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁).r (diagEmb t₀ * q.out) (e_dc q).out := by
    have heq : e_dc q = Quotient.mk _ (diagEmb t₀ * q.out) := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    exact Quotient.exact (heq.symm.trans (Quotient.out_eq (e_dc q)).symm)
  obtain ⟨hφ_eq, hcard⟩ := quadTwistedEllDoubleCoset_inv F 𝔫 hφ hrel
  rw [hcard, hcard_eq q.out, hφ_eq]
  congr 2
  simp only [γ₁, map_mul, map_inv, quadSigmaGL2Adele_diagEmb]; group

lemma ellAngle_sigma_mul_eq_base
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (t₀ γ₀ h_conj : GL (Fin 2) (quadExtField F d)) (δ_F : GL (Fin 2) F)
    (hconj : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
      h_conj * quadTwistedNormGL2 F d γ₀ * h_conj⁻¹) (τ : InfinitePlace F) :
    let γ₁ := t₀ * γ₀ * (quadSigmaGL2 F d t₀)⁻¹
    ellAngle (quadSigmaGL2 F d γ₁ * γ₁) (quadPlaceSection F d τ) = ellAngle δ_F τ := by
  intro γ₁
  have hN : quadSigmaGL2 F d γ₁ * γ₁ = (h_conj * t₀⁻¹ * γ₁)⁻¹ *
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F *
      (h_conj * t₀⁻¹ * γ₁) := by
    rw [hconj]
    simp only [γ₁, quadTwistedNormGL2, map_mul, map_inv, quadSigmaGL2_involutive F hσ]; group
  rw [hN, ellAngle_conj]
  have htr : Matrix.trace ((Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F :
        GL (Fin 2) (quadExtField F d)) : Matrix (Fin 2) (Fin 2) (quadExtField F d)) =
      algebraMap F (quadExtField F d) (Matrix.trace (δ_F : Matrix (Fin 2) (Fin 2) F)) := by
    simp [Matrix.trace_fin_two]
  have hdet : ((Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F).det :
        quadExtField F d) = algebraMap F (quadExtField F d) (δ_F.det : F) := by
    rw [Matrix.GeneralLinearGroup.map_det]; rfl
  simp only [ellAngle, htr, hdet, realEmb_algebraMap_comap, comap_quadPlaceSection]

end Lib.HilbertGalois
