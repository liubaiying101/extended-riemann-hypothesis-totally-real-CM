module

public import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertGalois.Quaternion.GL2EllipticBijection
import Lib.HilbertGalois.Quaternion.GL2EllipticSupport
import Lib.Speed
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma ell_fib_sum (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (B : (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) → ℂ)
    (hB_inv : ∀ (t : PTGroup F 𝔫 c'.out.out) q, B (t • q) = B q)
    (o_G : MulAction.orbitRel.Quotient (PTGroup F 𝔫 c'.out.out) (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) :
    let γ₀ := c'.out.out
    let PT := PTGroup F 𝔫 γ₀
    let E := SignVec F
    let G_K := GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫
    let A (ε : E) : ℂ := ∏ τ : InfinitePlace F, ellOrbital1D k (((ε τ : ℤ) : ℝ) * ellOrientSign γ₀ τ * ellAngle γ₀ τ)
    let π : MulAction.orbitRel.Quotient PT (E × G_K) → MulAction.orbitRel.Quotient PT G_K :=
      Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩
    (∑' f : {o_X // π o_X = o_G}, (Nat.card (MulAction.stabilizer PT f.1.out) : ℂ)⁻¹ * B f.1.out.2 * A f.1.out.1) =
      ((Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out) * ∑ ε : E, A ε := by
  intro γ₀ PT E G_K A π
  have hA_inv (t : PT) (ε : E) : A (t • ε) = A ε := by
    induction t using QuotientGroup.induction_on with | H t => exact archProd_sign_conj_centralizer hk 𝔫 hZ hc' t.2 ε
  let q₀ := o_G.out; let H := MulAction.stabilizer PT q₀
  obtain ⟨hs₀, hq₀⟩ := decompOf_spec P 𝔫 ((1 : E), q₀)
  have h_pair_fin : Finite (MulAction.stabilizer PT ((1 : E), q₀)) := by
    let s₀ := (decompOf P 𝔫 ((1 : E), q₀)).2.1
    let γ₁ : GL2Plus F := ⟨s₀⁻¹ * γ₀ * s₀, isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hc' s₀)⟩
    have hγ₁_ell : IsTotallyImaginaryElliptic (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1 := by
      obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp
        (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫)))
      have h1' : (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1⁻¹ * γ₁.1 =
          Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
      have hc0 : γ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α =
          Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁.1 :=
        Units.ext (Matrix.ext fun i j ↦ by
          simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
      have hc : γ₁.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ =
          (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ * γ₁.1 := by
        calc γ₁.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹
            = (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ *
                (Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁.1) *
                (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ := by group
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ *
                (γ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α) *
                (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ := by rw [hc0]
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ * γ₁.1 := by group
      have h2 : (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1 =
          Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ * γ₁.1 := by
        calc (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1
            = γ₁.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ := by rw [← h1']; group
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ * γ₁.1 := hc
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ * γ₁.1 := by rw [map_inv]
      rw [h2]
      exact isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj hc' s₀) α⁻¹
    have _ := finite_projGamma_elliptic_stabilizer P 𝔫 (decompOf P 𝔫 ((1 : E), q₀)).1
      (QuotientGroup.mk γ₁) hγ₁_ell
    exact Nat.finite_of_card_ne_zero (by rw [← stabilizer_PT_pair_card P 𝔫 hc' hs₀ hq₀]; exact Nat.card_pos.ne')
  let K_H := ((detSignPT 𝔫 γ₀).comp H.subtype).ker
  have hK_fin : Finite K_H := Finite.of_injective (fun k : K_H ↦ (⟨k.1.1, by
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk]
    exact Prod.ext (by change detSignPT 𝔫 γ₀ k.1.1 * 1 = 1; rw [show detSignPT 𝔫 γ₀ k.1.1 = 1 from k.2, one_mul]) k.1.2⟩ :
      MulAction.stabilizer PT ((1 : E), q₀)))
    (fun a b h ↦ by rcases a with ⟨⟨a, ha1⟩, ha2⟩; rcases b with ⟨⟨b, hb1⟩, hb2⟩; cases congrArg Subtype.val h; rfl)
  have hQ_fin : Finite (H ⧸ K_H) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange _).symm.toEquiv
  have hH_fin : Finite H := Nat.finite_of_card_ne_zero (by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K_H]; exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  have : Fintype H := Fintype.ofFinite H
  let e_fib : MulAction.orbitRel.Quotient H E ≃ {o_X // π o_X = o_G} :=
    Equiv.ofBijective (Quotient.lift (fun ε : E ↦ (⟨Quotient.mk _ (ε, q₀), Quotient.out_eq o_G⟩ : {o_X // π o_X = o_G}))
      fun ε₁ ε₂ ⟨h, hh⟩ ↦ Subtype.ext <| Quotient.sound ⟨h.1, Prod.ext hh h.2⟩)
      ⟨fun a₁ a₂ h ↦ Quotient.inductionOn₂ a₁ a₂ (fun ε₁ ε₂ h ↦ by
          obtain ⟨t, ht⟩ := Quotient.exact (Subtype.ext_iff.mp h)
          exact Quotient.sound ⟨⟨t, (Prod.ext_iff.mp ht).2⟩, (Prod.ext_iff.mp ht).1⟩) h,
        fun ⟨o_X, ho_X⟩ ↦ by
          induction o_X using Quotient.inductionOn with
          | h p =>
            obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact ((Quotient.out_eq o_G).trans ho_X.symm))
            refine ⟨Quotient.mk _ (t • p.1), Subtype.ext <| Quotient.sound ⟨t, Prod.ext rfl ht⟩⟩⟩
  rw [← e_fib.tsum_eq]
  have h_term (e_H : MulAction.orbitRel.Quotient H E) :
      (Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) : ℂ)⁻¹ * B (e_fib e_H).1.out.2 * A (e_fib e_H).1.out.1 =
        (Nat.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ * B q₀ * A e_H.out := by
    let ε := e_H.out
    have horb : (e_fib e_H).1.out ∈ MulAction.orbit PT (ε, q₀) :=
      Quotient.exact ((Quotient.out_eq (e_fib e_H).1).trans (by rw [← Quotient.out_eq e_H]; rfl))
    obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp horb
    have hcard : Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) = Nat.card (MulAction.stabilizer H ε) := by
      rw [← stabilizer_conj_card horb]
      exact (Nat.card_congr (Equiv.ofBijective (fun s : MulAction.stabilizer H ε ↦ (⟨s.1.1, by
        rw [MulAction.mem_stabilizer_iff, Prod.smul_mk]; exact Prod.ext s.2 s.1.2⟩ : MulAction.stabilizer PT (ε, q₀)))
        ⟨fun a b h ↦ by rcases a with ⟨⟨a, ha1⟩, ha2⟩; rcases b with ⟨⟨b, hb1⟩, hb2⟩; cases congrArg Subtype.val h; rfl,
         fun ⟨t, ht⟩ ↦ ⟨⟨⟨t, (Prod.ext_iff.mp ht).2⟩, (Prod.ext_iff.mp ht).1⟩, rfl⟩⟩)).symm
    rw [hcard, ← ht, Prod.smul_mk, hB_inv, hA_inv]
  simp_rw [h_term, tsum_fintype]
  have h_orb_stab (e_H : MulAction.orbitRel.Quotient H E) :
      (Nat.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ * B q₀ * A e_H.out =
        (Nat.card H : ℂ)⁻¹ * B q₀ * ∑ x : MulAction.orbit H e_H.out, A x.1 := by
    have hsum_orb : (∑ x : MulAction.orbit H e_H.out, A x.1) = (Fintype.card (MulAction.orbit H e_H.out) : ℂ) * A e_H.out := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun ⟨_, h, rfl⟩ _ ↦ hA_inv h.1 e_H.out
    have hc1 : (Fintype.card (MulAction.orbit H e_H.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨e_H.out, MulAction.mem_orbit_self _⟩⟩).ne'
    have hc2 : (Nat.card (MulAction.stabilizer H e_H.out) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hc3 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hsum_orb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcast : (Fintype.card (MulAction.orbit H e_H.out) : ℂ) * (Fintype.card (MulAction.stabilizer H e_H.out) : ℂ) =
        (Fintype.card H : ℂ) := by exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group H e_H.out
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
        have heq : Quotient.mk (MulAction.orbitRel H E) ε = e_H := (Quotient.out_eq e_H) ▸ Quotient.sound hε
        subst heq; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_sigma']; congr 1
  exact Fintype.sum_equiv e_part (fun p ↦ A p.2.1) A fun _ ↦ rfl

/-- Summing weighted elliptic `projGamma P 𝔫 c`-orbits across `c ∈ NarrowClassGroup F` over a
fixed `GL₂(F) / Z_{K₁(𝔫)}` conjugacy class `c'` yields `gl2EllOrbitalTerm k 𝔫 φ c'`. -/
theorem sum_elliptic_orbits_eq_gl2EllOrbitalTerm (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫))
    (hc' : IsTotallyImaginaryElliptic c'.out.out) :
    ∑' c : NarrowClassGroup F,
      ∑' o : {o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) //
        ConjClasses.mk (QuotientGroup.mk o.out.out.1 : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = c'},
        (Nat.card (MulAction.stabilizer (projGamma P 𝔫 c) o.1.out) : ℂ)⁻¹ *
          φ ((componentRep P c)⁻¹ * diagEmb o.1.out.out.1 * componentRep P c) *
          ∏ τ : InfinitePlace F,
            ellOrbital1D k (ellOrientSign o.1.out.out.1 τ * ellAngle o.1.out.out.1 τ) =
      gl2EllOrbitalTerm k 𝔫 φ c' := by
  let γ₀ := c'.out.out; let PT := PTGroup F 𝔫 γ₀; let E := SignVec F; let G_K := GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫
  let e_orb := ellOrbEquiv P 𝔫 hc'
  let lhsTerm : EllTarget P 𝔫 c' → ℂ := fun p ↦ (Nat.card (MulAction.stabilizer (projGamma P 𝔫 p.1) p.2.1.out) : ℂ)⁻¹ *
    φ ((componentRep P p.1)⁻¹ * diagEmb p.2.1.out.out.1 * componentRep P p.1) * archProd k p.2.1.out.out.1
  let A (ε : E) : ℂ := ∏ τ : InfinitePlace F, ellOrbital1D k (((ε τ : ℤ) : ℝ) * ellOrientSign γ₀ τ * ellAngle γ₀ τ)
  let B (q : G_K) : ℂ := φ (q.out⁻¹ * diagEmb γ₀ * q.out)
  let rhsTerm (o_X : MulAction.orbitRel.Quotient PT (E × G_K)) : ℂ :=
    (Nat.card (MulAction.stabilizer PT o_X.out) : ℂ)⁻¹ * B o_X.out.2 * A o_X.out.1
  have hB_inv : ∀ (t : PT) (q : G_K), B (t • q) = B q := fun t q ↦ by
    induction t using QuotientGroup.induction_on with
    | H t =>
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (diagEmb t.1 * q.out)
      have hqt : (QuotientGroup.mk t : PT) • q = QuotientGroup.mk (diagEmb t.1 * q.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      exact (gl2EllDoubleCoset_inv 𝔫 hφ ⟨t, k₀, by rw [hqt, hk₀]⟩).1
  have hφ_match (o_X : MulAction.orbitRel.Quotient PT (E × G_K)) :
      φ ((componentRep P (e_orb o_X).1)⁻¹ * diagEmb (e_orb o_X).2.1.out.out.1 * componentRep P (e_orb o_X).1) = B o_X.out.2 := by
    have heq : e_orb o_X = ellOrbΦ₀ P 𝔫 hc' o_X.out := ellOrbEquiv_out P 𝔫 hc' o_X
    have h1 := decompOf_spec P 𝔫 o_X.out; rcases hd : decompOf P 𝔫 o_X.out with ⟨c, s, u⟩
    rw [hd] at h1; dsimp only at h1; obtain ⟨_, hq⟩ := h1
    let γ₁ : GL2Plus F := ⟨s⁻¹ * γ₀ * s, isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hc' s)⟩
    have heq2 : e_orb o_X = ellMkOrb P 𝔫 hc' c s := by rw [heq]; dsimp [ellOrbΦ₀]; rw [hd]
    have hc_eq : (e_orb o_X).1 = c := congrArg Sigma.fst heq2
    have ho_eq : hc_eq ▸ (e_orb o_X).2.1 = Quotient.mk _ (QuotientGroup.mk γ₁) :=
      ellTarget_snd_eq heq2 hc_eq
    generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
    dsimp only at hc_eq ho_eq; subst hc_eq
    obtain ⟨δ, a, ha, hout⟩ := orbit_out_rep P 𝔫 c'' γ₁ o' ho_eq
    rw [hout]; obtain ⟨v, hv, hv_eq⟩ := δ.2.2
    have hv' : (componentRep P c'')⁻¹ * diagEmb δ.1 * componentRep P c'' = v := by
      have h1' : componentRep P c'' * v * (componentRep P c'')⁻¹ = diagEmb δ.1 := hv_eq; rw [← h1']; group
    have ha_comm : ∀ x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], diagEmb a * x = x * diagEmb a := by
      obtain ⟨α, rfl⟩ := ha.1; intro x; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rw [show (componentRep P c'')⁻¹ * diagEmb (δ.1 * γ₁.1 * δ.1⁻¹ * a) * componentRep P c'' =
        v * (u.1 * (o_X.out.2.out⁻¹ * diagEmb γ₀ * o_X.out.2.out) * u.1⁻¹) * v⁻¹ * diagEmb a by
      simp only [map_mul, map_inv, γ₁, ← hq]; rw [← hv']; simp only [mul_assoc, ha_comm]; group]
    rw [hφ.2.1 _ ha.2, hφ.2.1 v⁻¹ ((K1 𝔫).inv_mem hv), hφ.1 v hv, hφ.2.1 u.1⁻¹ ((K1 𝔫).inv_mem u.2), hφ.1 u.1 u.2]
  have hmatch (o_X : MulAction.orbitRel.Quotient PT (E × G_K)) : lhsTerm (e_orb o_X) = rhsTerm o_X := by
    have hφm := hφ_match o_X
    have heq : e_orb o_X = ellOrbΦ₀ P 𝔫 hc' o_X.out := ellOrbEquiv_out P 𝔫 hc' o_X
    have h1 := decompOf_spec P 𝔫 o_X.out; rcases hd : decompOf P 𝔫 o_X.out with ⟨c, s, u⟩
    rw [hd] at h1; dsimp only at h1; obtain ⟨hs, hq⟩ := h1
    let γ₁ : GL2Plus F := ⟨s⁻¹ * γ₀ * s, isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hc' s)⟩
    have heq2 : e_orb o_X = ellMkOrb P 𝔫 hc' c s := by rw [heq]; dsimp [ellOrbΦ₀]; rw [hd]
    have hc_eq : (e_orb o_X).1 = c := congrArg Sigma.fst heq2
    have ho_eq : hc_eq ▸ (e_orb o_X).2.1 = Quotient.mk _ (QuotientGroup.mk γ₁) :=
      ellTarget_snd_eq heq2 hc_eq
    have hstab : Nat.card (MulAction.stabilizer (projGamma P 𝔫 (e_orb o_X).1) (e_orb o_X).2.1.out) =
        Nat.card (MulAction.stabilizer PT o_X.out) := by
      have hstab1 := stabilizer_PT_pair_card P 𝔫 hc' hs hq
      generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
      dsimp only at hc_eq ho_eq ⊢; subst hc_eq
      have horb_s : o'.out ∈ MulAction.orbit (projGamma P 𝔫 c'') (QuotientGroup.mk γ₁) :=
        Quotient.exact ((Quotient.out_eq o').trans ho_eq)
      rw [← stabilizer_conj_card horb_s, hstab1]
    have harch : archProd k (e_orb o_X).2.1.out.out.1 = A o_X.out.1 := by
      generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
      dsimp only at hc_eq ho_eq ⊢; subst hc_eq; dsimp only at ho_eq ⊢
      have harch1 : archProd k (Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c'') (GL2PlusQuot 𝔫))
          (QuotientGroup.mk γ₁)).out.out.1 = A o_X.out.1 := by
        obtain ⟨δ, a, ha, hout⟩ := orbit_out_rep P 𝔫 c'' γ₁ _ rfl
        rw [hout, archProd_conj_mul_center hk 𝔫 hZ (isTotallyImaginaryElliptic_conj hc' s) δ.2.1 ha]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        have hds : detSign s τ = sgn1 (realEmb τ (s.det : F)) := rfl
        rw [ellAngle_conj, ellOrientSign_conj hc' s τ, ← hs, hds]
        dsimp only [sgn1]
        by_cases hp : 0 < realEmb τ (s.det : F)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
          simp only [Units.val_one, Int.cast_one, one_mul]; rfl
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]; rfl
      exact (congrArg (fun x : MulAction.orbitRel.Quotient (projGamma P 𝔫 c'') (GL2PlusQuot 𝔫) ↦
        archProd k x.out.out.1) ho_eq).trans harch1
    dsimp only [lhsTerm, rhsTerm]; rw [hstab, hφm, harch]
  have h_ell_of_target : ∀ p : EllTarget P 𝔫 c', IsTotallyImaginaryElliptic p.2.1.out.out.1 := fun ⟨c, ⟨o, ho⟩⟩ ↦ by
    obtain ⟨sh, hsh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (ho.trans c'.out_eq'.symm))
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective sh
    obtain ⟨⟨α, hα⟩, _⟩ := QuotientGroup.eq.mp (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, QuotientGroup.out_eq', ← hsh]; group :
      (QuotientGroup.mk (s⁻¹ * γ₀ * s) : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = QuotientGroup.mk o.out.out.1)
    have hcomm : (s⁻¹ * γ₀ * s) * Matrix.GeneralLinearGroup.scalar (Fin 2) α =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α * (s⁻¹ * γ₀ * s) :=
      Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
    rw [show o.out.out.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α * (s⁻¹ * γ₀ * s) by
      rw [← hcomm, hα]; group]
    exact isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj hc' s) α
  have hfin_c (c : NarrowClassGroup F) : Set.Finite {o : {o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) //
      ConjClasses.mk (QuotientGroup.mk o.out.out.1 : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = c'} |
      φ ((componentRep P c)⁻¹ * diagEmb o.1.out.out.1 * componentRep P c) ≠ 0} :=
    ((finite_elliptic_orbits_support P 𝔫 hφ c).preimage Subtype.coe_injective.injOn).subset fun o ho ↦ ⟨h_ell_of_target ⟨c, o⟩, ho⟩
  have hfin_target : Set.Finite {p : EllTarget P 𝔫 c' | φ ((componentRep P p.1)⁻¹ * diagEmb p.2.1.out.out.1 * componentRep P p.1) ≠ 0} := by
    have : Finite (NarrowClassGroup F) := NarrowClassGroup.instFinite
    rw [show {p : EllTarget P 𝔫 c' | φ ((componentRep P p.1)⁻¹ * diagEmb p.2.1.out.out.1 * componentRep P p.1) ≠ 0} =
        ⋃ c : NarrowClassGroup F, Sigma.mk c '' {o | φ ((componentRep P c)⁻¹ * diagEmb o.1.out.out.1 * componentRep P c) ≠ 0} by
      ext ⟨c, o⟩
      exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨c, o, h, rfl⟩,
        fun h ↦ by obtain ⟨c₁, ⟨o₁, ho₁, hce⟩⟩ := Set.mem_iUnion.mp h; cases hce; exact ho₁⟩]
    exact Set.finite_iUnion fun c ↦ (hfin_c c).image _
  have hsum_lhs : ∀ c : NarrowClassGroup F, Summable fun o ↦ lhsTerm ⟨c, o⟩ := fun c ↦
    summable_of_ne_finset_zero (s := (hfin_c c).toFinset) fun o ho ↦
      by_contra fun h0 ↦ ho ((hfin_c c).mem_toFinset.mpr fun hφ0 ↦ h0 (by simp [lhsTerm, hφ0]))
  have hsum_target : Summable lhsTerm :=
    summable_of_ne_finset_zero (s := hfin_target.toFinset) fun p hp ↦
      by_contra fun h0 ↦ hp (hfin_target.mem_toFinset.mpr fun hφ0 ↦ h0 (by simp [lhsTerm, hφ0]))
  have hsum_rhs : Summable rhsTerm := (e_orb.summable_iff.mpr hsum_target).congr fun o_X ↦ hmatch o_X
  let π : MulAction.orbitRel.Quotient PT (E × G_K) → MulAction.orbitRel.Quotient PT G_K :=
    Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩
  have h_lhs_eq : (∑' c : NarrowClassGroup F, ∑' o, lhsTerm ⟨c, o⟩) = ∑' o_X, rhsTerm o_X := by
    rw [← hsum_target.tsum_sigma' hsum_lhs, ← e_orb.tsum_eq lhsTerm]; exact tsum_congr hmatch
  have hsum_G : Summable fun o_G : MulAction.orbitRel.Quotient PT G_K ↦
      (Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out := by
    have hinj : Function.Injective (fun o_G : MulAction.orbitRel.Quotient PT G_K ↦ e_orb (Quotient.mk _ ((1 : E), o_G.out))) :=
      fun o₁ o₂ h ↦ by
        have h' := congrArg π (e_orb.injective h)
        have h1 : π (Quotient.mk _ ((1 : E), o₁.out)) = o₁ := Quotient.out_eq o₁
        have h2 : π (Quotient.mk _ ((1 : E), o₂.out)) = o₂ := Quotient.out_eq o₂
        exact h1.symm.trans (h'.trans h2)
    have hfin_G : Set.Finite {o_G : MulAction.orbitRel.Quotient PT G_K |
        (Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out ≠ 0} := by
      refine (hfin_target.preimage hinj.injOn).subset fun o_G ho ↦ ?_
      have hneq : B o_G.out ≠ 0 := fun h0 ↦ ho (by simp [h0])
      let x : MulAction.orbitRel.Quotient PT (E × G_K) := Quotient.mk _ ((1 : E), o_G.out)
      have horb : x.out ∈ MulAction.orbit PT ((1 : E), o_G.out) := Quotient.exact (Quotient.out_eq x)
      obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp horb
      have hB' : B x.out.2 = B o_G.out := by rw [← ht, Prod.smul_mk, hB_inv]
      change φ ((componentRep P (e_orb x).1)⁻¹ * diagEmb (e_orb x).2.1.out.out.1 * componentRep P (e_orb x).1) ≠ 0
      rw [hφ_match x, hB']; exact hneq
    exact summable_of_ne_finset_zero (s := hfin_G.toFinset) fun o_G ho ↦
      by_contra fun h0 ↦ ho (hfin_G.mem_toFinset.mpr h0)
  change (∑' c : NarrowClassGroup F, ∑' o, lhsTerm ⟨c, o⟩) = gl2EllOrbitalTerm k 𝔫 φ c'
  rw [h_lhs_eq, ← (Equiv.sigmaFiberEquiv π).tsum_eq]
  change (∑' p : (Σ y : MulAction.orbitRel.Quotient PT G_K, {x // π x = y}), rhsTerm p.2.1) = gl2EllOrbitalTerm k 𝔫 φ c'
  rw [Summable.tsum_sigma' (f := fun p : (Σ o_G, {o_X // π o_X = o_G}) ↦ rhsTerm p.2.1)
      (fun o_G ↦ hsum_rhs.subtype _) ((Equiv.sigmaFiberEquiv π).summable_iff.mpr hsum_rhs)]
  have h_rhs_fib : (∑' o_G : MulAction.orbitRel.Quotient PT G_K, ∑' f : {o_X // π o_X = o_G}, rhsTerm f.1) =
      ∑' o_G : MulAction.orbitRel.Quotient PT G_K, ((Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out) * ∑ ε : E, A ε :=
    tsum_congr fun o_G ↦ ell_fib_sum P hk 𝔫 hZ hc' B hB_inv o_G
  rw [h_rhs_fib, hsum_G.tsum_mul_right, mul_comm _ (∑ ε : E, A ε)]
  have h_arch_sum : ∑ ε : E, A ε = ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle γ₀ τ) + ellOrbital1D k (-ellAngle γ₀ τ)) := by
    let s₀ : E := fun τ ↦ if 0 < realEmb τ (γ₀.1 1 0) then 1 else -1
    rw [Fintype.sum_equiv (Equiv.mulRight s₀) _ (fun ε ↦ ∏ τ : InfinitePlace F, ellOrbital1D k (((ε τ : ℤ) : ℝ) * ellAngle γ₀ τ))
      fun ε ↦ ?_]
    · rw [← Fintype.prod_sum (fun τ (u : ℤˣ) ↦ ellOrbital1D k (((u : ℤ) : ℝ) * ellAngle γ₀ τ))]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp, Finset.sum_pair (by decide)]
      simp
    · change A ε = ∏ τ : InfinitePlace F, ellOrbital1D k (((((ε * s₀) τ : ℤˣ) : ℤ) : ℝ) * ellAngle γ₀ τ)
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [show (ε * s₀) τ = ε τ * s₀ τ from rfl]
      dsimp only [s₀, ellOrientSign]; congr 1
      by_cases hp : 0 < realEmb τ (γ₀.1 1 0)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        simp only [mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        simp only [Units.val_neg, Int.cast_neg, mul_neg, mul_one]
  let e_G := ellDoubleCosetEquiv 𝔫 γ₀
  rw [h_arch_sum, gl2EllOrbitalTerm, ite_eq_left_iff.mpr fun h ↦ absurd hc' h]; congr 1
  rw [← e_G.tsum_eq]; refine tsum_congr fun o_G ↦ ?_
  have hrel : (gl2EllDoubleCosetSetoid 𝔫 γ₀).r o_G.out.out (e_G o_G).out := by
    have heq : e_G o_G = Quotient.mk _ o_G.out.out := by
      conv_lhs => rw [← Quotient.out_eq o_G]
      rfl
    exact Quotient.exact (heq.symm.trans (Quotient.out_eq (e_G o_G)).symm)
  have ⟨hφ_eq, hcard_eq⟩ := gl2EllDoubleCoset_inv 𝔫 hφ hrel
  rw [← stabilizer_PT_coset_card o_G.out.out, QuotientGroup.out_eq'] at hcard_eq
  rw [← hcard_eq]; dsimp only [B]; rw [hφ_eq]

end Lib.HilbertGalois