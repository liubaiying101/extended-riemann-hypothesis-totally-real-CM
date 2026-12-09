module

public import Lib.HilbertGalois.Quaternion.QuadTwistedEllSign
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.QuadTwistedEllBijection
import Lib.HilbertGalois.Quaternion.QuadTwistedEllBookFiber
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# `2^g` orientation double-coset summation for twisted elliptic orbital integrals

Main theorem:
* `sum_quadTwisted_elliptic_orbits_eq_orbitalTerm`: summing the weighted twisted elliptic
  `projGamma P₀ (quadExtLevel F d 𝔫) c`-orbits across `c ∈ NarrowClassGroup (quadExtField F d)`
  in a fixed twisted conjugacy class `c'` yields `quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`.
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

/-- Summing weighted twisted elliptic `projGamma P₀ (quadExtLevel F d 𝔫) c`-orbits across
`c ∈ NarrowClassGroup (quadExtField F d)` over a fixed twisted conjugacy class `c'` yields
`quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`. -/
theorem sum_quadTwisted_elliptic_orbits_eq_orbitalTerm
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (hfin : ∀ c : NarrowClassGroup (quadExtField F d),
      Set.Finite {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
          (QuadTwistedQuot F d 𝔫) |
        IsQuadTwistedElliptic F d (QuadTwistedQuot.out F o.out).1 ∧
          φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
            diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) ≠ 0})
    (c' : Quotient (quadTwistedConjSetoid F d 𝔫)) (hc' : IsQuadTwistedElliptic F d c'.out) :
    ∑' c : NarrowClassGroup (quadExtField F d),
      ∑' o : {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
            (QuadTwistedQuot F d 𝔫) //
          Quotient.mk (quadTwistedConjSetoid F d 𝔫) (QuadTwistedQuot.out F o.out).1 = c'},
        (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) o.1.out) : ℂ)⁻¹ *
          (φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
              diagEmb (QuadTwistedQuot.out F o.1.out).1 * componentRep P₀ c) *
            ∏ τ : InfinitePlace F, ellOrbital1D k
              (ellOrientSign (quadSigmaGL2 F d (QuadTwistedQuot.out F o.1.out).1 *
                  (QuadTwistedQuot.out F o.1.out).1) (quadPlaceSection F d τ) *
                ellAngle (quadSigmaGL2 F d (QuadTwistedQuot.out F o.1.out).1 *
                  (QuadTwistedQuot.out F o.1.out).1) (quadPlaceSection F d τ))) =
      quadTwistedEllOrbitalTerm F d k 𝔫 φ c' := by
  obtain ⟨t₀, hγ₁_pos⟩ := exists_twistedConj_mem_GL2Plus F h2 hσ hc'
  let γ₁ := t₀ * c'.out * (quadSigmaGL2 F d t₀)⁻¹
  have hrel01 : (quadTwistedConjSetoid F d 𝔫).r c'.out γ₁ := ⟨t₀, 1, by simp [γ₁]⟩
  have hγ₁_cls : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ₁ = c' :=
    (Quotient.sound ((quadTwistedConjSetoid F d 𝔫).symm hrel01)).trans (Quotient.out_eq c')
  have hγ₁_ell : IsQuadTwistedElliptic F d γ₁ :=
    (quadTwisted_type_of_rel F h2 hσ 𝔫 hrel01).2.2.mp hc'
  let PT := QuadPTGroup F d 𝔫 γ₁; let E := SignVec F
  let G_K := GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)
  let N' := quadSigmaGL2 F d γ₁ * γ₁
  let e_orb := quadEllOrbEquiv F h2 hσ P₀ 𝔫 hγ₁_pos hγ₁_cls
  let lhsTerm : QuadEllTarget F P₀ 𝔫 c' → ℂ := fun p ↦
    (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) p.1) p.2.1.out) : ℂ)⁻¹ *
      (φ ((quadSigmaGL2Adele F d (componentRep P₀ p.1))⁻¹ *
          diagEmb (QuadTwistedQuot.out F p.2.1.out).1 * componentRep P₀ p.1) *
        quadArchProd F k (QuadTwistedQuot.out F p.2.1.out).1)
  let A (ε : E) : ℂ := ∏ τ : InfinitePlace F, ellOrbital1D k
    (((ε τ : ℤ) : ℝ) * ellOrientSign N' (quadPlaceSection F d τ) *
      ellAngle N' (quadPlaceSection F d τ))
  let B (q : G_K) : ℂ := φ (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out)
  let rhsTerm (o_X : MulAction.orbitRel.Quotient PT (E × G_K)) : ℂ :=
    (Nat.card (MulAction.stabilizer PT o_X.out) : ℂ)⁻¹ * (B o_X.out.2 * A o_X.out.1)
  have hB_inv : ∀ (t : PT) (q : G_K), B (t • q) = B q := fun t q ↦ by
    obtain ⟨t, rfl⟩ : ∃ t', QuadPTGroup.mk F t' = t := ⟨_, QuadPTGroup.mk_out F t⟩
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 (quadExtLevel F d 𝔫)) (diagEmb t.1 * q.out)
    have hqt : QuadPTGroup.mk F t • q = QuotientGroup.mk (diagEmb t.1 * q.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have hrel : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁).r q.out (QuadPTGroup.mk F t • q).out :=
      ⟨t, k₀, by rw [hqt, hk₀]⟩
    exact (quadTwistedEllDoubleCoset_inv F 𝔫 hφ hrel).1
  have hφ_match (o_X : MulAction.orbitRel.Quotient PT (E × G_K)) :
      φ ((quadSigmaGL2Adele F d (componentRep P₀ (e_orb o_X).1))⁻¹ *
          diagEmb (QuadTwistedQuot.out F (e_orb o_X).2.1.out).1 * componentRep P₀ (e_orb o_X).1) =
        B o_X.out.2 := by
    have heq := quadEllOrbEquiv_out F h2 hσ P₀ 𝔫 hγ₁_pos hγ₁_cls o_X
    have h1 := quadDecompOf_spec F hσ P₀ 𝔫 o_X.out
    rcases hd : quadDecompOf F hσ P₀ 𝔫 o_X.out with ⟨c, s, u⟩
    rw [hd] at h1; dsimp only at h1; obtain ⟨hs, hq⟩ := h1
    have hs_pos := twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁_pos hs
    let γ₂ : GL2Plus (quadExtField F d) := ⟨s⁻¹ * γ₁ * quadSigmaGL2 F d s, hs_pos⟩
    have heq2 : e_orb o_X = quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c s hs_pos := by
      rw [heq]; dsimp only [quadEllOrbΦ₀]; simp only [hd]
    have hc_eq : (e_orb o_X).1 = c := congrArg Sigma.fst heq2
    have ho_eq : hc_eq ▸ (e_orb o_X).2.1 = Quotient.mk _ (QuadTwistedQuot.mk F 𝔫 γ₂) :=
      quadEllTarget_snd_eq F heq2 hc_eq
    generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
    dsimp only at hc_eq ho_eq; subst hc_eq
    obtain ⟨δ, a, ha, hout⟩ := quadOrbit_out_rep F P₀ 𝔫 c'' γ₂ o' ho_eq
    rw [hout]; obtain ⟨v, hv, hv_eq⟩ := δ.2.2
    have hv' : (componentRep P₀ c'')⁻¹ * diagEmb δ.1 * componentRep P₀ c'' = v := by
      have h1' : componentRep P₀ c'' * v * (componentRep P₀ c'')⁻¹ = diagEmb δ.1 := hv_eq
      rw [← h1']; group
    have hσv' : (quadSigmaGL2Adele F d (componentRep P₀ c''))⁻¹ *
        diagEmb (quadSigmaGL2 F d δ.1) * quadSigmaGL2Adele F d (componentRep P₀ c'') =
        quadSigmaGL2Adele F d v := by
      have h1' := congrArg (quadSigmaGL2Adele F d) hv'
      simpa only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb] using h1'
    have hσq : diagEmb (quadSigmaGL2 F d s) * componentRep P₀ c'' * quadSigmaGL2Adele F d u.1 =
        quadSigmaGL2Adele F d o_X.out.2.out := by
      have h1' := congrArg (quadSigmaGL2Adele F d) hq
      simpa only [map_mul, quadSigmaGL2Adele_diagEmb, quadSigmaGL2Adele_involutive F hσ] using h1'
    have ha_comm : ∀ x : GL (Fin 2) (New.𝔸f (quadExtField F d)), diagEmb a * x = x * diagEmb a := by
      obtain ⟨α, rfl⟩ := ha.1; intro x; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm]
    rw [show (quadSigmaGL2Adele F d (componentRep P₀ c''))⁻¹ *
          diagEmb (quadSigmaGL2 F d δ.1 * γ₂.1 * δ.1⁻¹ * a) * componentRep P₀ c'' =
        quadSigmaGL2Adele F d v * (u.1 * (o_X.out.2.out⁻¹ * diagEmb γ₁ *
          quadSigmaGL2Adele F d o_X.out.2.out) * (quadSigmaGL2Adele F d u.1)⁻¹) *
          v⁻¹ * diagEmb a by
      rw [← hσv', ← hv', ← hσq, ← hq]
      simp only [map_mul, map_inv, γ₂, mul_assoc, ha_comm]; group]
    rw [hφ.2.1 _ ha.2, hφ.2.1 v⁻¹ ((K1 (quadExtLevel F d 𝔫)).inv_mem hv),
      hφ.1 _ (quadSigmaGL2Adele_mem_K1 F 𝔫 hv),
      hφ.2.1 _ ((K1 (quadExtLevel F d 𝔫)).inv_mem (quadSigmaGL2Adele_mem_K1 F 𝔫 u.2)),
      hφ.1 u.1 u.2]
  have hmatch (o_X : MulAction.orbitRel.Quotient PT (E × G_K)) : lhsTerm (e_orb o_X) = rhsTerm o_X := by
    have hφm := hφ_match o_X
    have heq := quadEllOrbEquiv_out F h2 hσ P₀ 𝔫 hγ₁_pos hγ₁_cls o_X
    have h1 := quadDecompOf_spec F hσ P₀ 𝔫 o_X.out
    rcases hd : quadDecompOf F hσ P₀ 𝔫 o_X.out with ⟨c, s, u⟩
    rw [hd] at h1; dsimp only at h1; obtain ⟨hs, hq⟩ := h1
    have hs_pos := twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁_pos hs
    let γ₂ : GL2Plus (quadExtField F d) := ⟨s⁻¹ * γ₁ * quadSigmaGL2 F d s, hs_pos⟩
    have heq2 : e_orb o_X = quadEllMkOrb F hσ P₀ 𝔫 hγ₁_cls c s hs_pos := by
      rw [heq]; dsimp only [quadEllOrbΦ₀]; simp only [hd]
    have hc_eq : (e_orb o_X).1 = c := congrArg Sigma.fst heq2
    have ho_eq : hc_eq ▸ (e_orb o_X).2.1 = Quotient.mk _ (QuadTwistedQuot.mk F 𝔫 γ₂) :=
      quadEllTarget_snd_eq F heq2 hc_eq
    have hstab : Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) (e_orb o_X).1)
        (e_orb o_X).2.1.out) = Nat.card (MulAction.stabilizer PT o_X.out) := by
      have hstab1 := stabilizer_quadPT_pair_card F h2 hσ P₀ 𝔫 hγ₁_pos hs hq
      generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
      dsimp only at hc_eq ho_eq ⊢; subst hc_eq
      have horb_s : o'.out ∈ MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c'')
          (QuadTwistedQuot.mk F 𝔫 γ₂) := Quotient.exact ((Quotient.out_eq o').trans ho_eq)
      rw [← stabilizer_conj_card horb_s, hstab1]
    have harch : quadArchProd F k (QuadTwistedQuot.out F (e_orb o_X).2.1.out).1 = A o_X.out.1 := by
      generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
      dsimp only at hc_eq ho_eq ⊢; subst hc_eq; dsimp only at ho_eq ⊢
      have harch1 : quadArchProd F k (QuadTwistedQuot.out F
          (Quotient.mk (MulAction.orbitRel (projGamma P₀ (quadExtLevel F d 𝔫) c'')
            (QuadTwistedQuot F d 𝔫)) (QuadTwistedQuot.mk F 𝔫 γ₂)).out).1 = A o_X.out.1 := by
        obtain ⟨δ, a, ha, hout⟩ := quadOrbit_out_rep F P₀ 𝔫 c'' γ₂ _ rfl
        have hγ₂_ell : IsQuadTwistedElliptic F d γ₂.1 :=
          (quadTwisted_type_of_rel F h2 hσ 𝔫 ⟨s⁻¹, 1, by simp [γ₂]⟩).2.2.mp hγ₁_ell
        rw [hout, quadArchProd_conj_mul_center F h2 hσ hk 𝔫 hZ₀ hγ₂_ell γ₂.2 δ.2.1 ha]
        exact quadArchProd_twistedConj_eq F hσ hγ₁_ell hs
      exact (congrArg (fun x : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c'')
          (QuadTwistedQuot F d 𝔫) ↦ quadArchProd F k (QuadTwistedQuot.out F x.out).1) ho_eq).trans
        harch1
    dsimp only [lhsTerm, rhsTerm]; rw [hstab, hφm, harch]
  have h_ell_of_target : ∀ p : QuadEllTarget F P₀ 𝔫 c',
      IsQuadTwistedElliptic F d (QuadTwistedQuot.out F p.2.1.out).1 := fun ⟨c, ⟨o, ho⟩⟩ ↦
    (quadTwisted_type_of_rel F h2 hσ 𝔫
      (Quotient.exact (ho.trans (Quotient.out_eq c').symm))).2.2.mpr hc'
  have hfin_c (c : NarrowClassGroup (quadExtField F d)) :
      Set.Finite {o : {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
          (QuadTwistedQuot F d 𝔫) //
          Quotient.mk (quadTwistedConjSetoid F d 𝔫) (QuadTwistedQuot.out F o.out).1 = c'} |
        φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          diagEmb (QuadTwistedQuot.out F o.1.out).1 * componentRep P₀ c) ≠ 0} :=
    ((hfin c).preimage Subtype.coe_injective.injOn).subset fun o ho ↦ ⟨h_ell_of_target ⟨c, o⟩, ho⟩
  have hfin_target : Set.Finite {p : QuadEllTarget F P₀ 𝔫 c' |
      φ ((quadSigmaGL2Adele F d (componentRep P₀ p.1))⁻¹ *
        diagEmb (QuadTwistedQuot.out F p.2.1.out).1 * componentRep P₀ p.1) ≠ 0} := by
    have : Finite (NarrowClassGroup (quadExtField F d)) := NarrowClassGroup.instFinite
    rw [show {p : QuadEllTarget F P₀ 𝔫 c' |
          φ ((quadSigmaGL2Adele F d (componentRep P₀ p.1))⁻¹ *
            diagEmb (QuadTwistedQuot.out F p.2.1.out).1 * componentRep P₀ p.1) ≠ 0} =
        ⋃ c : NarrowClassGroup (quadExtField F d), Sigma.mk c '' {o |
          φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
            diagEmb (QuadTwistedQuot.out F o.1.out).1 * componentRep P₀ c) ≠ 0} by
      ext ⟨c, o⟩
      exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨c, o, h, rfl⟩,
        fun h ↦ by obtain ⟨c₁, ⟨o₁, ho₁, hce⟩⟩ := Set.mem_iUnion.mp h; cases hce; exact ho₁⟩]
    exact Set.finite_iUnion fun c ↦ (hfin_c c).image _
  have hsum_lhs : ∀ c : NarrowClassGroup (quadExtField F d), Summable fun o ↦ lhsTerm ⟨c, o⟩ :=
    fun c ↦ summable_of_ne_finset_zero (s := (hfin_c c).toFinset) fun o ho ↦
      by_contra fun h0 ↦ ho ((hfin_c c).mem_toFinset.mpr fun hφ0 ↦ h0 (by simp [lhsTerm, hφ0]))
  have hsum_target : Summable lhsTerm :=
    summable_of_ne_finset_zero (s := hfin_target.toFinset) fun p hp ↦
      by_contra fun h0 ↦ hp (hfin_target.mem_toFinset.mpr fun hφ0 ↦ h0 (by simp [lhsTerm, hφ0]))
  have hsum_rhs : Summable rhsTerm := (e_orb.summable_iff.mpr hsum_target).congr hmatch
  let π : MulAction.orbitRel.Quotient PT (E × G_K) → MulAction.orbitRel.Quotient PT G_K :=
    Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩
  have h_lhs_eq : (∑' c : NarrowClassGroup (quadExtField F d), ∑' o, lhsTerm ⟨c, o⟩) =
      ∑' o_X, rhsTerm o_X := by
    rw [← hsum_target.tsum_sigma' hsum_lhs, ← e_orb.tsum_eq lhsTerm]; exact tsum_congr hmatch
  have hsum_G : Summable fun o_G : MulAction.orbitRel.Quotient PT G_K ↦
      (Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out := by
    have hinj : Function.Injective (fun o_G : MulAction.orbitRel.Quotient PT G_K ↦
        e_orb (Quotient.mk _ ((1 : E), o_G.out))) := fun o₁ o₂ h ↦ by
      have h' := congrArg π (e_orb.injective h)
      have h1 : π (Quotient.mk _ ((1 : E), o₁.out)) = o₁ := Quotient.out_eq o₁
      have h2' : π (Quotient.mk _ ((1 : E), o₂.out)) = o₂ := Quotient.out_eq o₂
      exact h1.symm.trans (h'.trans h2')
    have hfin_G : Set.Finite {o_G : MulAction.orbitRel.Quotient PT G_K |
        (Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out ≠ 0} := by
      refine (hfin_target.preimage hinj.injOn).subset fun o_G ho ↦ ?_
      have hneq : B o_G.out ≠ 0 := fun h0 ↦ ho (by simp [h0])
      let x : MulAction.orbitRel.Quotient PT (E × G_K) := Quotient.mk _ ((1 : E), o_G.out)
      have horb : x.out ∈ MulAction.orbit PT ((1 : E), o_G.out) := Quotient.exact (Quotient.out_eq x)
      obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp horb
      have hB' : B x.out.2 = B o_G.out := by rw [← ht, Prod.smul_mk, hB_inv]
      change φ ((quadSigmaGL2Adele F d (componentRep P₀ (e_orb x).1))⁻¹ *
        diagEmb (QuadTwistedQuot.out F (e_orb x).2.1.out).1 * componentRep P₀ (e_orb x).1) ≠ 0
      rw [hφ_match x, hB']; exact hneq
    exact summable_of_ne_finset_zero (s := hfin_G.toFinset) fun o_G ho ↦
      by_contra fun h0 ↦ ho (hfin_G.mem_toFinset.mpr h0)
  change (∑' c : NarrowClassGroup (quadExtField F d), ∑' o, lhsTerm ⟨c, o⟩) =
    quadTwistedEllOrbitalTerm F d k 𝔫 φ c'
  rw [h_lhs_eq, ← (Equiv.sigmaFiberEquiv π).tsum_eq]
  change (∑' p : (Σ y : MulAction.orbitRel.Quotient PT G_K, {x // π x = y}), rhsTerm p.2.1) =
    quadTwistedEllOrbitalTerm F d k 𝔫 φ c'
  rw [Summable.tsum_sigma' (f := fun p : (Σ o_G, {o_X // π o_X = o_G}) ↦ rhsTerm p.2.1)
      (fun o_G ↦ hsum_rhs.subtype _) ((Equiv.sigmaFiberEquiv π).summable_iff.mpr hsum_rhs)]
  have h_rhs_fib : (∑' o_G : MulAction.orbitRel.Quotient PT G_K,
        ∑' f : {o_X // π o_X = o_G}, rhsTerm f.1) =
      ∑' o_G : MulAction.orbitRel.Quotient PT G_K,
        ((Nat.card (MulAction.stabilizer PT o_G.out) : ℂ)⁻¹ * B o_G.out) * ∑ ε : E, A ε :=
    tsum_congr fun o_G ↦ quadEll_fib_sum F h2 hσ hk 𝔫 hZ₀ hγ₁_ell B hB_inv o_G
  rw [h_rhs_fib, hsum_G.tsum_mul_right, mul_comm _ (∑ ε : E, A ε)]
  have h_arch_sum : ∑ ε : E, A ε =
      ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle N' (quadPlaceSection F d τ)) +
        ellOrbital1D k (-ellAngle N' (quadPlaceSection F d τ))) := by
    let s₀ : E := fun τ ↦ if 0 < realEmb (quadPlaceSection F d τ) (N'.1 1 0) then 1 else -1
    rw [Fintype.sum_equiv (Equiv.mulRight s₀) _
      (fun ε ↦ ∏ τ : InfinitePlace F, ellOrbital1D k (((ε τ : ℤ) : ℝ) *
        ellAngle N' (quadPlaceSection F d τ))) fun ε ↦ ?_]
    · rw [← Fintype.prod_sum (fun τ (u : ℤˣ) ↦
          ellOrbital1D k (((u : ℤ) : ℝ) * ellAngle N' (quadPlaceSection F d τ)))]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by
        ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp, Finset.sum_pair (by decide)]
      simp
    · change A ε = ∏ τ : InfinitePlace F, ellOrbital1D k (((((ε * s₀) τ : ℤˣ) : ℤ) : ℝ) *
        ellAngle N' (quadPlaceSection F d τ))
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [show (ε * s₀) τ = ε τ * s₀ τ from rfl]
      dsimp only [s₀, ellOrientSign]; congr 1
      by_cases hp : 0 < realEmb (quadPlaceSection F d τ) (N'.1 1 0)
      · simp only [hp, ite_true, mul_one]
      · simp only [hp, ite_false, Units.val_neg, Int.cast_neg, mul_neg, mul_one]
  have hex := (isQuadTwistedElliptic_iff F h2 hσ c'.out).mp hc'
  have hterm_eq : quadTwistedEllOrbitalTerm F d k 𝔫 φ c' =
      (∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle (Classical.choose hex) τ) +
          ellOrbital1D k (-ellAngle (Classical.choose hex) τ))) *
        ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 c'.out),
          ((quadTwistedEllStabCard F d 𝔫 c'.out q.out : ℂ)⁻¹) *
            φ (q.out⁻¹ * diagEmb c'.out * quadSigmaGL2Adele F d q.out) := by
    dsimp only [quadTwistedEllOrbitalTerm]
    simp only [hex, ↓reduceDIte]
  rw [h_arch_sum, hterm_eq]
  congr 1
  · obtain ⟨h_conj, hconj_eq, -⟩ := Classical.choose_spec hex
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [ellAngle_sigma_mul_eq_base F hσ t₀ c'.out h_conj (Classical.choose hex) hconj_eq τ]
  · rw [← quadTwisted_doubleCoset_conj_tsum F 𝔫 hφ t₀ c'.out]
    let e_G := quadEllDoubleCosetEquiv F 𝔫 γ₁
    rw [← e_G.tsum_eq]; refine tsum_congr fun o_G ↦ ?_
    have hrel : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁).r o_G.out.out (e_G o_G).out := by
      have heq : e_G o_G = Quotient.mk _ o_G.out.out := by
        conv_lhs => rw [← Quotient.out_eq o_G]
        rfl
      exact Quotient.exact (heq.symm.trans (Quotient.out_eq (e_G o_G)).symm)
    obtain ⟨hφ_eq, hcard_eq⟩ := quadTwistedEllDoubleCoset_inv F 𝔫 hφ hrel
    rw [← stabilizer_quadPT_coset_card F 𝔫 γ₁ o_G.out.out, QuotientGroup.out_eq'] at hcard_eq
    rw [← hcard_eq]; dsimp only [B]; rw [hφ_eq]

end Lib.HilbertGalois
