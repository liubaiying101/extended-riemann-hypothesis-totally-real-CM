module

public import Lib.HilbertGalois.Quaternion.DetTwistForms
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Lib.HilbertGalois.Quaternion.GL2EllipticBijection
import Lib.HilbertGalois.Quaternion.GL2EllipticSupport
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Twist-invariance and linearity of `gl2EllOrbitalTerm`

* `finite_ellDoubleCoset_support`: for `IsGL2TestFn (K1 𝔪) Φ` and totally imaginary elliptic
  `γ₀`, only finitely many double cosets `q : Quotient (gl2EllDoubleCosetSetoid 𝔪 γ₀)` support
  `Φ (q.out⁻¹ * diagEmb γ₀ * q.out) ≠ 0`.
* `gl2EllOrbitalTerm_detTwistTestFn`: `gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F ρ φ) c' =
  gl2EllOrbitalTerm k 𝔪 φ c'` whenever `ρ` vanishes on `det(GL2Plus F)`.
* `sum_gl2EllOrbitalTerm_quadRamTestProj`: `∑ ψ, gl2EllOrbitalTerm k 𝔪 (φ_ψ) c' =
  (Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹ * gl2EllOrbitalTerm k 𝔪 (∑ q, φ(q·q⁻¹)) c'`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [Algebra F New.Ω] in
private lemma isTotallyImaginaryElliptic_mem_GL2Plus_aux {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) : γ ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]
  intro τ _
  have hTD := hγ τ
  have hsq : 0 ≤ (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))) ^ 2 := sq_nonneg _
  simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using
    show 0 < realEmb τ (γ.det : F) by linarith

omit [Algebra F New.Ω] in
/-- For `IsGL2TestFn (K1 𝔪) Φ` and totally imaginary elliptic `γ₀ = c'.out.out`, only finitely
many double cosets `q : Quotient (gl2EllDoubleCosetSetoid 𝔪 γ₀)` satisfy
`Φ (q.out⁻¹ * diagEmb γ₀ * q.out) ≠ 0`. -/
theorem finite_ellDoubleCoset_support (𝔪 : (Ideal (𝓞 F))⁰)
    {Φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hΦ : IsGL2TestFn (K1 𝔪) Φ)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out) :
    Set.Finite {q : Quotient (gl2EllDoubleCosetSetoid 𝔪 c'.out.out) |
      Φ (q.out⁻¹ * diagEmb c'.out.out * q.out) ≠ 0} := by
  let P : PolarizationData F := Classical.arbitrary _
  let γ₀ := c'.out.out
  let PT := PTGroup F 𝔪 γ₀
  let e_dc := ellDoubleCosetEquiv 𝔪 γ₀
  let e_orb := ellOrbEquiv P 𝔪 hc'
  let toOrbX : Quotient (gl2EllDoubleCosetSetoid 𝔪 γ₀) →
      MulAction.orbitRel.Quotient PT (SignVec F × (GL (Fin 2) (New.𝔸f F) ⧸ K1 𝔪)) :=
    fun q ↦ Quotient.mk _ (1, (e_dc.symm q).out)
  have htoOrbX_inj : Function.Injective toOrbX := fun q₁ q₂ h ↦ by
    obtain ⟨t, ht⟩ := Quotient.exact h
    have ht2 : t • (e_dc.symm q₂).out = (e_dc.symm q₁).out := congrArg Prod.snd ht
    have heq : Quotient.mk (MulAction.orbitRel PT (GL (Fin 2) (New.𝔸f F) ⧸ K1 𝔪))
        (e_dc.symm q₁).out =
        Quotient.mk _ (e_dc.symm q₂).out := Quotient.sound ⟨t, ht2⟩
    rw [Quotient.out_eq, Quotient.out_eq] at heq
    exact e_dc.symm.injective heq
  have hι_inj : Function.Injective (e_orb ∘ toOrbX) := e_orb.injective.comp htoOrbX_inj
  have hfin_tgt : Set.Finite {tgt : EllTarget P 𝔪 c' |
      Φ ((componentRep P tgt.1)⁻¹ * diagEmb tgt.2.1.out.out.1 * componentRep P tgt.1) ≠ 0} := by
    let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
    refine (Set.Finite.sigma (Set.finite_univ (α := NarrowClassGroup F)) fun c _ ↦
      (finite_elliptic_orbits_support P 𝔪 hΦ c).preimage Subtype.coe_injective.injOn).subset ?_
    intro tgt htgt
    refine ⟨Set.mem_univ tgt.1, ?_, htgt⟩
    have hconj : IsConj c'.out
        (QuotientGroup.mk tgt.2.1.out.out.1 : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (c'.out_eq'.trans tgt.2.2.symm)
    obtain ⟨gb, hgb⟩ := hconj
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (gb : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪)
    have hq : QuotientGroup.mk (s := gl2CenterUnitsIn 𝔪) (g * c'.out.out * g⁻¹) =
        QuotientGroup.mk (s := gl2CenterUnitsIn 𝔪) tgt.2.1.out.out.1 := by
      have h2 : (QuotientGroup.mk g * c'.out * (QuotientGroup.mk g)⁻¹ :
          GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪) = QuotientGroup.mk tgt.2.1.out.out.1 := by
        rw [hg, hgb.eq, mul_inv_cancel_right]
      rwa [← QuotientGroup.out_eq' c'.out] at h2
    obtain ⟨⟨a, ha⟩, -⟩ := QuotientGroup.eq.mp hq
    have heq : tgt.2.1.out.out.1 =
        Matrix.GeneralLinearGroup.scalar (Fin 2) a * (g * c'.out.out * g⁻¹) := by
      have h1 : (g * c'.out.out * g⁻¹)⁻¹ * tgt.2.1.out.out.1 =
          Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
      calc tgt.2.1.out.out.1
          = (g * c'.out.out * g⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by rw [← h1]; group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) a * (g * c'.out.out * g⁻¹) := by
          apply Units.ext; apply Matrix.ext; intro i j
          simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rw [heq]
    exact isTotallyImaginaryElliptic_scalar_mul
      (by simpa using isTotallyImaginaryElliptic_conj hc' g⁻¹) a
  refine (hfin_tgt.preimage hι_inj.injOn).subset fun q hq ↦ ?_
  change Φ ((componentRep P (e_orb (toOrbX q)).1)⁻¹ * diagEmb (e_orb (toOrbX q)).2.1.out.out.1 *
      componentRep P (e_orb (toOrbX q)).1) ≠ 0
  let o_X := toOrbX q
  have hΦ_match : Φ ((componentRep P (e_orb o_X).1)⁻¹ * diagEmb (e_orb o_X).2.1.out.out.1 *
      componentRep P (e_orb o_X).1) =
      Φ (o_X.out.2.out⁻¹ * diagEmb γ₀ * o_X.out.2.out) := by
    have heq : e_orb o_X = ellOrbΦ₀ P 𝔪 hc' o_X.out := ellOrbEquiv_out P 𝔪 hc' o_X
    have h1 := decompOf_spec P 𝔪 o_X.out
    rcases hd : decompOf P 𝔪 o_X.out with ⟨c, s, u⟩
    rw [hd] at h1; dsimp only at h1; obtain ⟨_, hq_eq⟩ := h1
    let γ₁ : GL2Plus F := ⟨s⁻¹ * γ₀ * s,
      isTotallyImaginaryElliptic_mem_GL2Plus_aux F (isTotallyImaginaryElliptic_conj hc' s)⟩
    have heq2 : e_orb o_X = ellMkOrb P 𝔪 hc' c s := by rw [heq]; dsimp [ellOrbΦ₀]; rw [hd]
    have hc_eq : (e_orb o_X).1 = c := congrArg Sigma.fst heq2
    have ho_eq : hc_eq ▸ (e_orb o_X).2.1 = Quotient.mk _ (QuotientGroup.mk γ₁) :=
      ellTarget_snd_eq heq2 hc_eq
    generalize e_orb o_X = tgt at hc_eq ho_eq ⊢
    rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
    dsimp only at hc_eq ho_eq; subst hc_eq
    obtain ⟨δ, a, ha, hout⟩ := orbit_out_rep P 𝔪 c'' γ₁ o' ho_eq
    rw [hout]
    obtain ⟨v, hv, hv_eq⟩ := δ.2.2
    have hv' : (componentRep P c'')⁻¹ * diagEmb δ.1 * componentRep P c'' = v := by
      have h1' : componentRep P c'' * v * (componentRep P c'')⁻¹ = diagEmb δ.1 := hv_eq
      rw [← h1']; group
    have ha_comm : ∀ x : GL (Fin 2) (New.𝔸f F), diagEmb a * x = x * diagEmb a := by
      obtain ⟨α, rfl⟩ := ha.1; intro x; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm]
    rw [show (componentRep P c'')⁻¹ * diagEmb (δ.1 * γ₁.1 * δ.1⁻¹ * a) * componentRep P c'' =
        v * (u.1 * (o_X.out.2.out⁻¹ * diagEmb γ₀ * o_X.out.2.out) * u.1⁻¹) * v⁻¹ * diagEmb a by
      simp only [map_mul, map_inv, γ₁, ← hq_eq]; rw [← hv']; simp only [mul_assoc, ha_comm]; group]
    rw [hΦ.2.1 _ ha.2, hΦ.2.1 v⁻¹ ((K1 𝔪).inv_mem hv), hΦ.1 v hv,
      hΦ.2.1 u.1⁻¹ ((K1 𝔪).inv_mem u.2), hΦ.1 u.1 u.2]
  have hB_eq : Φ (o_X.out.2.out⁻¹ * diagEmb γ₀ * o_X.out.2.out) =
      Φ (q.out⁻¹ * diagEmb γ₀ * q.out) := by
    obtain ⟨t, ht⟩ := Quotient.exact (Quotient.out_eq o_X)
    have ht2 : t • ((e_dc.symm q).out) = o_X.out.2 := congrArg Prod.snd ht
    have hpt_eq : Φ (o_X.out.2.out⁻¹ * diagEmb γ₀ * o_X.out.2.out) =
        Φ ((e_dc.symm q).out.out⁻¹ * diagEmb γ₀ * (e_dc.symm q).out.out) := by
      rw [← ht2]
      induction t using QuotientGroup.induction_on with
      | H t =>
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔪) (diagEmb t.1 * (e_dc.symm q).out.out)
        have hqt : (QuotientGroup.mk t : PT) • (e_dc.symm q).out =
            QuotientGroup.mk (diagEmb t.1 * (e_dc.symm q).out.out) := by
          conv_lhs => rw [← QuotientGroup.out_eq' (e_dc.symm q).out]
          rfl
        exact (gl2EllDoubleCoset_inv 𝔪 hΦ ⟨t, k₀, by rw [hqt, hk₀]⟩).1
    have hq_rel : (gl2EllDoubleCosetSetoid 𝔪 γ₀).r q.out (e_dc.symm q).out.out := by
      have h1 : Quotient.mk (gl2EllDoubleCosetSetoid 𝔪 γ₀) (e_dc.symm q).out.out = q := by
        have he := e_dc.apply_symm_apply q
        change Quotient.lift _ _ (e_dc.symm q) = q at he
        rwa [← Quotient.out_eq (e_dc.symm q), Quotient.lift_mk] at he
      exact Quotient.exact (h1.trans (Quotient.out_eq q).symm).symm
    exact hpt_eq.trans (gl2EllDoubleCoset_inv 𝔪 hΦ hq_rel).1
  rwa [hΦ_match, hB_eq]

omit [Algebra F New.Ω] in
theorem gl2EllOrbitalTerm_detTwistTestFn (k : ℕ) (𝔪 : (Ideal (𝓞 F))⁰)
    {ρ : (New.𝔸f F)ˣ →* ℂˣ} (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1)
    (φ : GL (Fin 2) (New.𝔸f F) → ℂ)
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪)) :
    gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F ρ φ) c' = gl2EllOrbitalTerm k 𝔪 φ c' := by
  dsimp only [gl2EllOrbitalTerm]
  split_ifs with hc'
  · congr 1
    refine tsum_congr fun q ↦ ?_
    have hdet : (q.out⁻¹ * diagEmb c'.out.out * q.out).det = (diagEmb c'.out.out).det := by
      simp [map_mul, map_inv, mul_comm]
    simp [detTwistTestFn, hdet, hρ_pos _ (isTotallyImaginaryElliptic_mem_GL2Plus_aux F hc')]
  · rfl

omit [Algebra F New.Ω] in
theorem gl2EllOrbitalTerm_smul (k : ℕ) (𝔪 : (Ideal (𝓞 F))⁰) (a : ℂ)
    (φ : GL (Fin 2) (New.𝔸f F) → ℂ)
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪)) :
    gl2EllOrbitalTerm k 𝔪 (a • φ) c' = a * gl2EllOrbitalTerm k 𝔪 φ c' := by
  dsimp only [gl2EllOrbitalTerm]
  split_ifs
  · have hmul : (∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔪 c'.out.out),
        ((gl2EllStabCard 𝔪 c'.out.out q.out : ℂ)⁻¹) *
          (a • φ) (q.out⁻¹ * diagEmb c'.out.out * q.out)) =
      a * ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔪 c'.out.out),
        ((gl2EllStabCard 𝔪 c'.out.out q.out : ℂ)⁻¹) *
          φ (q.out⁻¹ * diagEmb c'.out.out * q.out) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hmul]; ring
  · simp

theorem tsum_gl2EllOrbitalTerm_sum_quadRamTestProj (k : ℕ) {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (QuadRamQuot F d 𝔫)]
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (ρ : QuadRamChar F d 𝔫 → (New.𝔸f F)ˣ →* ℂˣ)
    (hρ : ∀ ψ : QuadRamChar F d 𝔫,
      (∀ u : K1 (quadRamModulus F d 𝔫), (ρ ψ u.1.det : ℂ) = evalQuadRamChar F ψ u) ∧
      (∀ γ ∈ GL2Plus F, ρ ψ (diagEmb γ).det = 1)) :
    ∑ ψ : QuadRamChar F d 𝔫,
      ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)),
        gl2EllOrbitalTerm k (quadRamModulus F d 𝔫)
          (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c' =
      ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) *
        ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)),
          gl2EllOrbitalTerm k (quadRamModulus F d 𝔫)
            (fun x ↦ ∑ q : QuadRamQuot F d 𝔫, φ (q.out.1 * x * q.out.1⁻¹)) c' := by
  let _ := Fintype.ofFinite (QuadRamChar F d 𝔫)
  let 𝔪 := quadRamModulus F d 𝔫
  have hΦ (ψ : QuadRamChar F d 𝔫) :
      IsGL2TestFn (K1 𝔪) (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) :=
    isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ
  have hsumm_c (ψ : QuadRamChar F d 𝔫) :
      Summable fun c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪) ↦
        gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c' :=
    summable_of_ne_finset_zero (s := (finite_support_gl2EllOrbitalTerm k 𝔪 (hΦ ψ)).toFinset)
      fun c' hc' ↦ by simpa [Set.Finite.mem_toFinset] using hc'
  rw [← Summable.tsum_finsetSum fun ψ _ ↦ hsumm_c ψ]
  have hsum_c' (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪)) :
      ∑ ψ : QuadRamChar F d 𝔫,
          gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c' =
        ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) *
          gl2EllOrbitalTerm k 𝔪
            (fun x ↦ ∑ q : QuadRamQuot F d 𝔫, φ (q.out.1 * x * q.out.1⁻¹)) c' := by
    have htw : ∀ ψ : QuadRamChar F d 𝔫,
        gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c' =
          gl2EllOrbitalTerm k 𝔪 (quadRamTestProj F d 𝔫 ψ φ) c' :=
      fun ψ ↦ gl2EllOrbitalTerm_detTwistTestFn F k 𝔪 (hρ ψ).2 _ c'
    simp_rw [htw]
    dsimp only [gl2EllOrbitalTerm]
    split_ifs with hc'
    · have hsumm_q (ψ : QuadRamChar F d 𝔫) :
          Summable fun q : Quotient (gl2EllDoubleCosetSetoid 𝔪 c'.out.out) ↦
            ((gl2EllStabCard 𝔪 c'.out.out q.out : ℂ)⁻¹) *
              quadRamTestProj F d 𝔫 ψ φ (q.out⁻¹ * diagEmb c'.out.out * q.out) := by
        refine summable_of_ne_finset_zero
          (s := (finite_ellDoubleCoset_support F 𝔪 (hΦ ψ) hc').toFinset) fun q hq ↦ ?_
        have h0 : detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)
            (q.out⁻¹ * diagEmb c'.out.out * q.out) = 0 := by
          by_contra hne
          exact hq ((Set.Finite.mem_toFinset _).mpr hne)
        have h0' : quadRamTestProj F d 𝔫 ψ φ (q.out⁻¹ * diagEmb c'.out.out * q.out) = 0 :=
          (mul_eq_zero.mp h0).resolve_left (Units.ne_zero _)
        simp [h0']
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun ψ _ ↦ hsumm_q ψ]
      have h_inner (q : Quotient (gl2EllDoubleCosetSetoid 𝔪 c'.out.out)) :
          ∑ ψ : QuadRamChar F d 𝔫,
              ((gl2EllStabCard 𝔪 c'.out.out q.out : ℂ)⁻¹) *
                quadRamTestProj F d 𝔫 ψ φ (q.out⁻¹ * diagEmb c'.out.out * q.out) =
            ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) *
              (((gl2EllStabCard 𝔪 c'.out.out q.out : ℂ)⁻¹) *
                ∑ u : QuadRamQuot F d 𝔫,
                  φ (u.out.1 * (q.out⁻¹ * diagEmb c'.out.out * q.out) * u.out.1⁻¹)) := by
        rw [← Finset.mul_sum]
        have hproj : ∑ ψ : QuadRamChar F d 𝔫,
            quadRamTestProj F d 𝔫 ψ φ (q.out⁻¹ * diagEmb c'.out.out * q.out) =
            ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) *
              ∑ u : QuadRamQuot F d 𝔫,
                φ (u.out.1 * (q.out⁻¹ * diagEmb c'.out.out * q.out) * u.out.1⁻¹) := by
          set x := q.out⁻¹ * diagEmb c'.out.out * q.out
          simp only [quadRamTestProj]
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hq12 (q₁ : QuadRamQuot F d 𝔫) :
              ∑ ψ : QuadRamChar F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
                  ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1) =
                (Nat.card (QuadRamQuot F d 𝔫) : ℂ) * φ (q₁.out.1 * x * q₁.out.1⁻¹) := by
            rw [Finset.sum_comm]
            have hq2 (q₂ : QuadRamQuot F d 𝔫) :
                ∑ ψ : QuadRamChar F d 𝔫,
                    ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1) =
                  (if q₁ * q₂ = 1 then (Fintype.card (QuadRamQuot F d 𝔫) : ℂ) else 0) *
                    φ (q₁.out.1 * x * q₂.out.1) := by
              rw [← Finset.sum_mul]
              congr 1
              simp_rw [← AddChar.map_add_eq_mul, ← ofMul_mul]
              exact sum_quadRamChar_eq_ite F (q₁ * q₂)
            simp_rw [hq2]
            have huniq : ∀ q₂ : QuadRamQuot F d 𝔫, q₁ * q₂ = 1 ↔ q₂ = q₁ := fun q₂ ↦ by
              have hinv : q₁⁻¹ = q₁ :=
                inv_eq_of_mul_eq_one_right (by simpa [sq] using quadRamQuot_sq_eq_one F q₁)
              exact ⟨fun h ↦ by rw [← hinv, eq_inv_of_mul_eq_one_right h],
                fun h ↦ by rw [h]; simpa [sq] using quadRamQuot_sq_eq_one F q₁⟩
            simp only [huniq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Nat.card_eq_fintype_card]
            congr 1
            have hsq : q₁.out.1 ^ 2 ∈ quadRamCore F d 𝔫 := sq_mem_quadRamCore F d 𝔫 q₁.out.2
            rw [show q₁.out.1 * x * q₁.out.1 = (q₁.out.1 * x * q₁.out.1⁻¹) * (q₁.out.1 ^ 2) by
              rw [sq]; group, hφ.2.1 _ hsq]
          have hsum_q1 : (∑ q₁ ∈ (@Finset.univ _ (Fintype.ofFinite (QuadRamQuot F d 𝔫))),
              ∑ ψ : QuadRamChar F d 𝔫,
                ∑ q₂ ∈ (@Finset.univ _ (Fintype.ofFinite (QuadRamQuot F d 𝔫))),
                  ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1)) =
              ∑ q₁ : QuadRamQuot F d 𝔫,
                (Nat.card (QuadRamQuot F d 𝔫) : ℂ) * φ (q₁.out.1 * x * q₁.out.1⁻¹) := by
            convert Finset.sum_congr rfl fun q₁ _ ↦ hq12 q₁
          rw [hsum_q1, ← Finset.mul_sum]
          have hcard : (Nat.card (QuadRamQuot F d 𝔫) : ℂ) ≠ 0 := by
            rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hcard]
        rw [hproj]; ring
      simp_rw [h_inner]
      rw [tsum_mul_left]
      ring
    · simp
  simp_rw [hsum_c']
  exact tsum_mul_left

end Lib.HilbertGalois
