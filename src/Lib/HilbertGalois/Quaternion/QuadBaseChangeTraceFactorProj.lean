module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchBase
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClassRel
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsUp
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
public import Lib.HilbertGalois.Quaternion.QuadTwistedBergman
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertGalois.Quaternion.IndefTraceMatchOrbital
import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
import Lib.HilbertGalois.Quaternion.QuadTwistedEllBijection
import Lib.HilbertGalois.Quaternion.QuadTwistedEllOrientations
import Lib.HilbertGalois.Quaternion.QuadTwistedEllSupport
import Lib.HilbertGalois.Quaternion.QuadTwistedStabFinite
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Lib.HilbertGalois.Quaternion.WeakApprox
import Lib.Speed
import Mathlib.Algebra.Order.Star.Real
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Projective-to-strict unfolding, double-coset subtype transfer, support, and archimedean helpers
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma trace_conj_gl2 {R : Type*} [CommRing R] (h M : GL (Fin 2) R) :
    Matrix.trace ((h * M * h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = Matrix.trace (M : Matrix (Fin 2) (Fin 2) R) := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma trace_inv_conj_gl2 {R : Type*} [CommRing R] (h M : GL (Fin 2) R) :
    Matrix.trace ((h⁻¹ * M * h : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = Matrix.trace (M : Matrix (Fin 2) (Fin 2) R) := by
  simpa only [inv_inv] using trace_conj_gl2 h⁻¹ M

private lemma scalarGL_comm {K : Type} [Field K] [NumberField K] (u : (New.𝔸f K)ˣ) (y : GL (Fin 2) (New.𝔸f K)) :
    scalarGL u * y = y * scalarGL u :=
  Units.ext <| Matrix.ext fun i j ↦ by simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Restricting `Z` to `Z ⊓ T` inside `genStabCard ι K Z T` leaves the stabilizer cardinality unchanged. -/
lemma genStabCard_inf_right {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A)
    (Z T : Subgroup H) (g : A) : genStabCard ι K (Z ⊓ T) T g = genStabCard ι K Z T g := by
  have hsub : (Z ⊓ T).subgroupOf (T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι) =
      Z.subgroupOf (T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι) := by ext s; exact ⟨fun hs ↦ hs.1, fun hs ↦ ⟨hs, s.2.1⟩⟩
  dsimp only [genStabCard]; rw [hsub]

/-- Transfers a `genDoubleCoset ι K T` orbital sum across an injective homomorphism `ι : H →* A`
to the mapped subgroup `T.map ι ≤ A`. -/
theorem tsum_genDoubleCoset_map_eq {H A : Type*} [Group H] [Group A]
    (ι : H →* A) (hι : Function.Injective ι) (K : Subgroup A) (Z T : Subgroup H)
    (hZ_conj : ∀ t ∈ T, ∀ z ∈ Z, t * z * t⁻¹ ∈ Z)
    (f : A → ℂ) (hf_inv : ∀ g₁ g₂, (genDoubleCoset ι K T).r g₁ g₂ → f g₁ = f g₂) :
    ∑' q : Quotient (genDoubleCoset ι K T), (genStabCard ι K Z T q.out : ℂ)⁻¹ * f q.out =
      ∑' p : Quotient (genDoubleCoset (T.map ι).subtype K ⊤),
        (genStabCard (T.map ι).subtype K ((Z.map ι).subgroupOf (T.map ι)) ⊤ p.out : ℂ)⁻¹ * f p.out := by
  let T' := T.map ι; let Z' := (Z.map ι).subgroupOf T'
  have hrel_iff (g₁ g₂ : A) : (genDoubleCoset ι K T).r g₁ g₂ ↔ (genDoubleCoset T'.subtype K ⊤).r g₁ g₂ :=
    ⟨fun ⟨t, u, h⟩ ↦ ⟨⟨⟨ι t.1, t.1, t.2, rfl⟩, trivial⟩, u, h⟩,
     fun ⟨t, u, h⟩ ↦ ⟨⟨t.1.2.choose, t.1.2.choose_spec.1⟩, u, by simpa [T'.coe_subtype, t.1.2.choose_spec.2] using h⟩⟩
  let eQuot : Quotient (genDoubleCoset ι K T) ≃ Quotient (genDoubleCoset T'.subtype K ⊤) :=
    { toFun := Quotient.map' id fun g₁ g₂ h ↦ (hrel_iff g₁ g₂).mp h, invFun := Quotient.map' id fun g₁ g₂ h ↦ (hrel_iff g₁ g₂).mpr h
      left_inv := Quotient.ind fun _ ↦ rfl, right_inv := Quotient.ind fun _ ↦ rfl }
  have hstab_map (x : A) : genStabCard T'.subtype K Z' ⊤ x = genStabCard ι K Z T x := by
    let S₁ := T ⊓ (K.map (MulAut.conj x).toMonoidHom).comap ι
    let S₂ := (⊤ : Subgroup T') ⊓ (K.map (MulAut.conj x).toMonoidHom).comap T'.subtype
    let eS : (S₁ ⧸ Z.subgroupOf S₁) ≃ (S₂ ⧸ Z'.subgroupOf S₂) :=
      { toFun := Quotient.map' (fun s ↦ ⟨⟨ι s.1, s.1, s.2.1, rfl⟩, trivial, s.2.2⟩) fun a b hab ↦
          QuotientGroup.leftRel_apply.mpr ⟨a.1⁻¹ * b.1, (QuotientGroup.leftRel_apply.mp hab : a⁻¹ * b ∈ Z.subgroupOf S₁), by simp [map_mul, map_inv]⟩
        invFun := Quotient.map' (fun s ↦ ⟨s.1.2.choose, s.1.2.choose_spec.1,
            show ι s.1.2.choose ∈ K.map (MulAut.conj x).toMonoidHom from by rw [s.1.2.choose_spec.2]; exact s.2.2⟩)
          fun a b hab ↦ QuotientGroup.leftRel_apply.mpr (by
            obtain ⟨z, hz, hzab⟩ := (QuotientGroup.leftRel_apply.mp hab : a⁻¹ * b ∈ Z'.subgroupOf S₂)
            have h1 : (a.1.2.choose)⁻¹ * b.1.2.choose = z := hι (by rw [map_mul, map_inv, a.1.2.choose_spec.2, b.1.2.choose_spec.2]; exact hzab.symm)
            change (a.1.2.choose)⁻¹ * b.1.2.choose ∈ Z; rw [h1]; exact hz)
        left_inv q := Quotient.inductionOn q fun s ↦ Quotient.sound (QuotientGroup.leftRel_apply.mpr (by
          change ((⟨ι s.1, s.1, s.2.1, rfl⟩ : T').2.choose)⁻¹ * s.1 ∈ Z
          rw [hι (⟨ι s.1, s.1, s.2.1, rfl⟩ : T').2.choose_spec.2, inv_mul_cancel]; exact Z.one_mem))
        right_inv q := Quotient.inductionOn q fun s ↦ Quotient.sound (QuotientGroup.leftRel_apply.mpr (by
          change (ι s.1.2.choose)⁻¹ * s.1.1 ∈ Z.map ι; rw [s.1.2.choose_spec.2, inv_mul_cancel]; exact (Z.map ι).one_mem)) }
    exact (Nat.card_congr eS).symm
  rw [← Equiv.tsum_eq eQuot]; refine tsum_congr fun q ↦ ?_
  have heq : eQuot q = Quotient.mk (genDoubleCoset T'.subtype K ⊤) q.out := by (conv_lhs => rw [← Quotient.out_eq q]); rfl
  have hrel : (genDoubleCoset ι K T).r q.out (eQuot q).out := (hrel_iff _ _).mpr (Quotient.exact (heq.symm.trans (Quotient.out_eq (eQuot q)).symm))
  rw [hstab_map, ← genStabCard_eq_of_equiv ι K Z T hZ_conj hrel, hf_inv _ _ hrel]

section ProjToStrictOrbital

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_quadTwistedEllDoubleCoset_support [NumberField.IsTotallyReal F] {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)] (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : IsQuadTwistedElliptic F d γ)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀) :
    Set.Finite {q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ) | φ₀ (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) ≠ 0} := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  obtain ⟨t₀, hγ₁_pos⟩ := exists_twistedConj_mem_GL2Plus F h2 hσ hγ
  let γ₁ := t₀ * γ * (quadSigmaGL2 F d t₀)⁻¹; let P₀ : PolarizationData F₀ := Classical.arbitrary _
  let e_orb := quadEllOrbEquiv F h2 hσ P₀ 𝔫 hγ₁_pos (c' := Quotient.mk _ γ₁) rfl; let e_G := quadEllDoubleCosetEquiv F 𝔫 γ₁
  have hφ_match (o_X : MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁) (SignVec F × (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀))) :
      φ₀ ((quadSigmaGL2Adele F d (componentRep P₀ (e_orb o_X).1))⁻¹ * diagEmb (QuadTwistedQuot.out F (e_orb o_X).2.1.out).1 * componentRep P₀ (e_orb o_X).1) =
        φ₀ (o_X.out.2.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d o_X.out.2.out) := by
    have heq := quadEllOrbEquiv_out F h2 hσ P₀ 𝔫 hγ₁_pos (c' := Quotient.mk _ γ₁) rfl o_X
    have h1 := quadDecompOf_spec F hσ P₀ 𝔫 o_X.out; rcases hd : quadDecompOf F hσ P₀ 𝔫 o_X.out with ⟨c, s, u⟩
    rw [hd] at h1; obtain ⟨hs, hq⟩ := h1; have hs_pos := twistedConj_mem_GL2Plus_of_detSign_eq_liftSign F hγ₁_pos hs
    let γ₂ : GL2Plus F₀ := ⟨s⁻¹ * γ₁ * quadSigmaGL2 F d s, hs_pos⟩
    have heq2 : e_orb o_X = quadEllMkOrb F hσ P₀ 𝔫 rfl c s hs_pos := by rw [heq]; dsimp only [quadEllOrbΦ₀]; simp only [hd]
    have hc_eq : (e_orb o_X).1 = c := congrArg Sigma.fst heq2
    have ho_eq : hc_eq ▸ (e_orb o_X).2.1 = Quotient.mk _ (QuadTwistedQuot.mk F 𝔫 γ₂) := quadEllTarget_snd_eq F heq2 hc_eq
    generalize e_orb o_X = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩; dsimp only at hc_eq ho_eq; subst hc_eq
    obtain ⟨δ, a, ha, hout⟩ := quadOrbit_out_rep F P₀ 𝔫 c'' γ₂ o' ho_eq; rw [hout]; obtain ⟨v, hv, hv_eq⟩ := δ.2.2
    have hv' : (componentRep P₀ c'')⁻¹ * diagEmb δ.1 * componentRep P₀ c'' = v := by
      change componentRep P₀ c'' * v * (componentRep P₀ c'')⁻¹ = diagEmb δ.1 at hv_eq; rw [← hv_eq]; group
    have hσv' : (quadSigmaGL2Adele F d (componentRep P₀ c''))⁻¹ * diagEmb (quadSigmaGL2 F d δ.1) * quadSigmaGL2Adele F d (componentRep P₀ c'') =
        quadSigmaGL2Adele F d v := by simpa only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb] using congrArg (quadSigmaGL2Adele F d) hv'
    have hσq : diagEmb (quadSigmaGL2 F d s) * componentRep P₀ c'' * quadSigmaGL2Adele F d u.1 = quadSigmaGL2Adele F d o_X.out.2.out := by
      simpa only [map_mul, quadSigmaGL2Adele_diagEmb, quadSigmaGL2Adele_involutive F hσ] using congrArg (quadSigmaGL2Adele F d) hq
    have ha_comm : ∀ x : GL (Fin 2) (New.𝔸f F₀), diagEmb a * x = x * diagEmb a := by
      obtain ⟨α, rfl⟩ := ha.1; intro x; exact Units.ext <| Matrix.ext fun i j ↦ by
        simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rw [show (quadSigmaGL2Adele F d (componentRep P₀ c''))⁻¹ * diagEmb (quadSigmaGL2 F d δ.1 * γ₂.1 * δ.1⁻¹ * a) * componentRep P₀ c'' =
        quadSigmaGL2Adele F d v * (u.1 * (o_X.out.2.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d o_X.out.2.out) * (quadSigmaGL2Adele F d u.1)⁻¹) *
          v⁻¹ * diagEmb a by rw [← hσv', ← hv', ← hσq, ← hq]; simp only [map_mul, map_inv, γ₂, mul_assoc, ha_comm]; group]
    rw [hφ₀.2.1 _ ha.2, hφ₀.2.1 v⁻¹ ((K1 𝔫₀).inv_mem hv), hφ₀.1 _ (quadSigmaGL2Adele_mem_K1 F 𝔫 hv),
      hφ₀.2.1 _ ((K1 𝔫₀).inv_mem (quadSigmaGL2Adele_mem_K1 F 𝔫 u.2)), hφ₀.1 u.1 u.2]
  have hfin_target : Set.Finite {p : QuadEllTarget F P₀ 𝔫 (Quotient.mk _ γ₁) |
      φ₀ ((quadSigmaGL2Adele F d (componentRep P₀ p.1))⁻¹ * diagEmb (QuadTwistedQuot.out F p.2.1.out).1 * componentRep P₀ p.1) ≠ 0} := by
    have : Finite (NarrowClassGroup F₀) := NarrowClassGroup.instFinite
    refine (Set.finite_iUnion fun c ↦ ((finite_quadTwisted_elliptic_orbits_support F hσ P₀ 𝔫 hφ₀ c).preimage
      Subtype.coe_injective.injOn).image (fun o ↦ (⟨c, o⟩ : QuadEllTarget F P₀ 𝔫 (Quotient.mk _ γ₁)))).subset
      fun ⟨c, o⟩ hne ↦ Set.mem_iUnion.mpr ⟨c, o, ⟨(quadTwisted_type_of_rel F h2 hσ 𝔫 (Quotient.exact o.2)).2.2.mpr
        ((quadTwisted_type_of_rel F h2 hσ 𝔫 ⟨t₀, 1, by simp [γ₁]⟩).2.2.mp hγ), hne⟩, rfl⟩
  let π : MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁) (SignVec F × (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀)) →
      MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁) (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀) :=
    Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩
  have hinj : Function.Injective (fun o_G : MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁) (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀) ↦
      e_orb (Quotient.mk _ ((1 : SignVec F), o_G.out))) := fun o₁ o₂ h ↦
    (Quotient.out_eq o₁).symm.trans ((congrArg π (e_orb.injective h)).trans (Quotient.out_eq o₂))
  have hfin_G : Set.Finite {o_G : MulAction.orbitRel.Quotient (QuadPTGroup F d 𝔫 γ₁) (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀) |
      φ₀ (o_G.out.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d o_G.out.out) ≠ 0} := by
    refine (hfin_target.preimage hinj.injOn).subset fun o_G ho ↦ ?_
    let x := Quotient.mk (MulAction.orbitRel (QuadPTGroup F d 𝔫 γ₁) (SignVec F × (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀))) ((1 : SignVec F), o_G.out)
    obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact (Quotient.out_eq x))
    obtain ⟨t', rfl⟩ : ∃ t', QuadPTGroup.mk F t' = t := ⟨_, QuadPTGroup.mk_out F t⟩
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫₀) (diagEmb t'.1 * o_G.out.out)
    have hqt : QuadPTGroup.mk F t' • o_G.out = QuotientGroup.mk (diagEmb t'.1 * o_G.out.out) := by (conv_lhs => rw [← QuotientGroup.out_eq' o_G.out]); rfl
    change φ₀ ((quadSigmaGL2Adele F d (componentRep P₀ (e_orb x).1))⁻¹ * diagEmb (QuadTwistedQuot.out F (e_orb x).2.1.out).1 * componentRep P₀ (e_orb x).1) ≠ 0
    rw [hφ_match x, ← ht, Prod.smul_mk, (quadTwistedEllDoubleCoset_inv F 𝔫 hφ₀ ⟨t', k₀, by rw [hqt, hk₀]⟩).1]; exact ho
  have hfin_γ₁ : Set.Finite {q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) | φ₀ (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out) ≠ 0} := by
    refine (hfin_G.image e_G).subset fun q hq ↦ ⟨e_G.symm q, ?_, e_G.apply_symm_apply q⟩
    have heq : e_G (e_G.symm q) = Quotient.mk _ (e_G.symm q).out.out := by (conv_lhs => rw [← Quotient.out_eq (e_G.symm q)]); rfl
    have hrel : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁).r (e_G.symm q).out.out q.out :=
      Quotient.exact (heq.symm.trans ((e_G.apply_symm_apply q).symm ▸ (Quotient.out_eq q).symm))
    change φ₀ ((e_G.symm q).out.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d (e_G.symm q).out.out) ≠ 0; rwa [← (quadTwistedEllDoubleCoset_inv F 𝔫 hφ₀ hrel).1]
  have hT_iff (t : GL (Fin 2) F₀) : t ∈ quadTwistedProjCentralizer F d 𝔫 γ ↔ t₀ * t * t₀⁻¹ ∈ quadTwistedProjCentralizer F d 𝔫 γ₁ := by
    change t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn 𝔫₀ ↔
      (t₀ * t * t₀⁻¹) * γ₁ * (quadSigmaGL2 F d (t₀ * t * t₀⁻¹))⁻¹ * γ₁⁻¹ ∈ gl2CenterUnitsIn 𝔫₀
    rw [show (t₀ * t * t₀⁻¹) * γ₁ * (quadSigmaGL2 F d (t₀ * t * t₀⁻¹))⁻¹ * γ₁⁻¹ =
        t₀ * (t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹) * t₀⁻¹ by simp only [γ₁, map_mul, map_inv]; group]
    exact ⟨fun h ↦ (instNormal_gl2CenterUnitsIn 𝔫₀).conj_mem _ h t₀, fun h ↦ by simpa [mul_assoc] using (instNormal_gl2CenterUnitsIn 𝔫₀).conj_mem _ h t₀⁻¹⟩
  let e_dc : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ) ≃ Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (diagEmb t₀ * g)) fun _ _ ⟨t, u, hu⟩ ↦
        Quotient.sound ⟨⟨t₀ * t.1 * t₀⁻¹, (hT_iff t.1).mp t.2⟩, u, by rw [hu]; simp only [map_mul, map_inv]; group⟩
      invFun := Quotient.lift (fun g ↦ Quotient.mk _ ((diagEmb t₀)⁻¹ * g)) fun _ _ ⟨t, u, hu⟩ ↦
        Quotient.sound ⟨⟨t₀⁻¹ * t.1 * t₀, (hT_iff _).mpr (by rw [show t₀ * (t₀⁻¹ * t.1 * t₀) * t₀⁻¹ = t.1 by group]; exact t.2)⟩,
          u, by rw [hu]; simp only [map_mul, map_inv]; group⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  refine (hfin_γ₁.preimage e_dc.injective.injOn).subset fun q hq ↦ ?_
  have heq : e_dc q = Quotient.mk _ (diagEmb t₀ * q.out) := by (conv_lhs => rw [← Quotient.out_eq q]); rfl
  have hrel : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁).r (diagEmb t₀ * q.out) (e_dc q).out := Quotient.exact (heq.symm.trans (Quotient.out_eq (e_dc q)).symm)
  change φ₀ ((e_dc q).out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d (e_dc q).out) ≠ 0
  rw [(quadTwistedEllDoubleCoset_inv F 𝔫 hφ₀ hrel).1,
    show (diagEmb t₀ * q.out)⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d (diagEmb t₀ * q.out) =
      q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out by simp only [γ₁, map_mul, map_inv, quadSigmaGL2Adele_diagEmb]; group]; exact hq

/-- Unfolds `quadTwistedEllDoubleCosetSetoid` to `quadTwistedStrictCent` with center `Z₀ ⊓ T_γ`. -/
theorem twistedProj_orbital_eq_strict [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d)
    [NumberField.IsTotallyReal (quadExtField F d)] (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀) :
    let 𝔫₀ := quadExtLevel F d 𝔫; let Z₀ := gl2CenterUnitsIn 𝔫₀; let T_γ := quadTwistedStrictCent F d γ
    ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ * φ₀ (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) =
      (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)⁻¹ *
        ∑' r : Quotient (genDoubleCoset diagEmb (K1 𝔫₀) T_γ),
          (genStabCard diagEmb (K1 𝔫₀) (Z₀ ⊓ T_γ) T_γ r.out : ℂ)⁻¹ * φ₀ (r.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d r.out) := by
  intro 𝔫₀ Z₀ T_γ; let K₀ := K1 𝔫₀; let P := quadTwistedProjCentralizer F d 𝔫 γ; let TZ := T_γ ⊔ Z₀
  let f : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ := fun g ↦ φ₀ (g⁻¹ * diagEmb γ * quadSigmaGL2Adele F d g)
  have hZ₀_comm : ∀ z ∈ Z₀, ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), diagEmb z * g = g * diagEmb z := fun z ⟨⟨a, ha⟩, _⟩ g ↦ by
    rw [← ha]; exact Units.ext <| Matrix.ext fun i j ↦ by simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hTP : TZ ≤ P := sup_le (quadTwistedStrictCent_le_proj F d 𝔫 γ) (Z0_le_quadTwistedProjCentralizer F d 𝔫 γ)
  have ePT := twistedProjCentralizerQuotEquiv F hd hσ htr hnorm 𝔫; have _ := finite_quadZ0NormOne_quot_rel F d hσ 𝔫
  have hγ_ell : IsQuadTwistedElliptic F d γ := (isQuadTwistedElliptic_iff F h2 hσ γ).mpr ⟨δ, 1, by simp [hnorm], hδ⟩
  have hfin_T (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
      Finite (↥(TZ ⊓ (K₀.map (MulAut.conj g).toMonoidHom).comap diagEmb) ⧸ Z₀.subgroupOf _) := by
    have _ := finite_quadTwistedEllStab F hσ 𝔫 hγ_ell g; exact finite_quotient_subgroupOf_mono Z₀ (inf_le_inf_right _ hTP)
  have hf_inv : ∀ g₁ g₂, (genDoubleCoset diagEmb K₀ P).r g₁ g₂ → f g₁ = f g₂ := fun _ _ h ↦ (quadTwistedEllDoubleCoset_inv F 𝔫 hφ₀ h).1.symm
  have hunf := unfold_proj_orbital_sum diagEmb K₀ Z₀ P TZ le_sup_right hTP
    (fun p _ z hz ↦ by rw [← gl2CenterUnitsIn_comm_gl2 hz p, mul_inv_cancel_right]; exact hz)
    (Finite.of_equiv _ ePT.symm) hfin_T f hf_inv (finite_quadTwistedEllDoubleCoset_support F h2 hσ 𝔫 hγ_ell hφ₀)
  have hZn : Z₀.Normal := ⟨fun n hn g ↦ by rwa [← gl2CenterUnitsIn_comm_gl2 hn g, mul_inv_cancel_right]⟩
  have hTZ_rel (g₁ g₂ : GL (Fin 2) (New.𝔸f (quadExtField F d))) : (genDoubleCoset diagEmb K₀ TZ).r g₁ g₂ ↔ (genDoubleCoset diagEmb K₀ T_γ).r g₁ g₂ := by
    refine ⟨fun ⟨t, u, h⟩ ↦ ?_, fun ⟨t, u, h⟩ ↦ ⟨⟨t.1, Subgroup.mem_sup_left t.2⟩, u, h⟩⟩
    have ht' : t.1 ∈ ((T_γ ⊔ Z₀ : Subgroup _) : Set _) := t.2
    rw [Subgroup.mul_normal (hN := hZn) T_γ Z₀] at ht'; obtain ⟨a, ha, z, hz, haz⟩ := Set.mem_mul.mp ht'
    refine ⟨⟨a, ha⟩, ⟨diagEmb z * u.1, K₀.mul_mem hz.2 u.2⟩, ?_⟩; rw [h, ← haz, map_mul, mul_assoc (diagEmb a), hZ₀_comm z hz g₁]; group
  let eTZ : Quotient (genDoubleCoset diagEmb K₀ TZ) ≃ Quotient (genDoubleCoset diagEmb K₀ T_γ) :=
    { toFun := Quotient.map' id fun g₁ g₂ h ↦ (hTZ_rel g₁ g₂).mp h, invFun := Quotient.map' id fun g₁ g₂ h ↦ (hTZ_rel g₁ g₂).mpr h
      left_inv := Quotient.ind fun _ ↦ rfl, right_inv := Quotient.ind fun _ ↦ rfl }
  have hstab_TZ (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) : genStabCard diagEmb K₀ Z₀ TZ g = genStabCard diagEmb K₀ (Z₀ ⊓ T_γ) T_γ g := by
    let C := (K₀.map (MulAut.conj g).toMonoidHom).comap diagEmb; let S₁ := TZ ⊓ C; let S₂ := T_γ ⊓ C
    let eS : (S₂ ⧸ (Z₀ ⊓ T_γ).subgroupOf S₂) ≃ (S₁ ⧸ Z₀.subgroupOf S₁) :=
      Equiv.ofBijective (Quotient.map' (fun a ↦ ⟨a.1, Subgroup.mem_sup_left a.2.1, a.2.2⟩) fun a b hab ↦
        QuotientGroup.leftRel_apply.mpr ((QuotientGroup.leftRel_apply.mp hab : a⁻¹ * b ∈ (Z₀ ⊓ T_γ).subgroupOf S₂).1))
        ⟨fun a b hab ↦ by
          induction a using Quotient.inductionOn' with | h s₁ => induction b using Quotient.inductionOn' with | h s₂ =>
          exact QuotientGroup.eq.mpr ⟨(QuotientGroup.eq.mp hab :
            (⟨s₁.1, Subgroup.mem_sup_left s₁.2.1, s₁.2.2⟩ : S₁)⁻¹ * ⟨s₂.1, Subgroup.mem_sup_left s₂.2.1, s₂.2.2⟩ ∈ Z₀.subgroupOf S₁),
            T_γ.mul_mem (T_γ.inv_mem s₁.2.1) s₂.2.1⟩,
         fun q ↦ by
          induction q using Quotient.inductionOn' with | h s =>
          have hs' : s.1 ∈ ((T_γ ⊔ Z₀ : Subgroup _) : Set _) := s.2.1
          rw [Subgroup.mul_normal (hN := hZn) T_γ Z₀] at hs'; obtain ⟨a, ha, z, hz, haz⟩ := Set.mem_mul.mp hs'
          have hZ₀_C : Z₀ ≤ C := fun z' hz' ↦ ⟨diagEmb z', hz'.2, by change g * diagEmb z' * g⁻¹ = diagEmb z'; rw [← hZ₀_comm z' hz' g, mul_inv_cancel_right]⟩
          refine ⟨QuotientGroup.mk ⟨a, ha, by rw [show a = s.1 * z⁻¹ by rw [← haz]; group]; exact C.mul_mem s.2.2 (C.inv_mem (hZ₀_C hz))⟩,
            QuotientGroup.eq.mpr (by change a⁻¹ * s.1 ∈ Z₀; rw [← haz]; simp only [inv_mul_cancel_left]; exact hz)⟩⟩
    exact (Nat.card_congr eS).symm
  have htsum_eq : ∑' r : Quotient (genDoubleCoset diagEmb K₀ TZ), (genStabCard diagEmb K₀ Z₀ TZ r.out : ℂ)⁻¹ * f r.out =
        ∑' r : Quotient (genDoubleCoset diagEmb K₀ T_γ), (genStabCard diagEmb K₀ (Z₀ ⊓ T_γ) T_γ r.out : ℂ)⁻¹ * f r.out := by
    rw [← Equiv.tsum_eq eTZ]; refine tsum_congr fun r ↦ ?_
    have heq : eTZ r = Quotient.mk (genDoubleCoset diagEmb K₀ T_γ) r.out := by (conv_lhs => rw [← Quotient.out_eq r]); rfl
    have hrel : (genDoubleCoset diagEmb K₀ TZ).r r.out (eTZ r).out := (hTZ_rel _ _).mpr (Quotient.exact (heq.symm.trans (Quotient.out_eq (eTZ r)).symm))
    rw [hstab_TZ, ← genStabCard_eq_of_equiv diagEmb K₀ (Z₀ ⊓ T_γ) T_γ (fun p hp z hz ↦
      ⟨by rw [← gl2CenterUnitsIn_comm_gl2 hz.1 p, mul_inv_cancel_right]; exact hz.1, T_γ.mul_mem (T_γ.mul_mem hp hz.2) (T_γ.inv_mem hp)⟩)
      ((hTZ_rel _ _).mp hrel), hf_inv _ _ (by obtain ⟨t, u, hu⟩ := hrel; exact ⟨⟨t.1, hTP t.2⟩, u, hu⟩)]
  have hcard_ne : (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← htsum_eq, ← hunf, Nat.card_congr ePT, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]; rfl

end ProjToStrictOrbital
section SupportHelpers
variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
/-- Nonvanishing of `gl2EllOrbitalTerm` for `quadRamConjAvg F d 𝔫 φ` (`SupportedOnTrUnitDetPos v₀ φ`)
forces `IsTotallyImaginaryElliptic` and nonzero trace. -/
theorem isEll_and_tr_ne_zero_of_gl2EllOrbitalTerm_ne_zero
    {d k : ℕ} (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (v₀ : New.FinPlace F) {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (htr : SupportedOnTrUnitDetPos v₀ φ) {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪)}
    (hc' : gl2EllOrbitalTerm k 𝔪 (quadRamConjAvg F d 𝔫 φ) c' ≠ 0) :
    IsTotallyImaginaryElliptic c'.out.out ∧ Matrix.trace (c'.out.out : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  let γ := c'.out.out; have hγ : IsTotallyImaginaryElliptic γ := by by_contra hnot; exact hc' (by simp [gl2EllOrbitalTerm, γ, hnot])
  refine ⟨hγ, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : Quotient (gl2EllDoubleCosetSetoid 𝔪 γ), quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb γ * q.out) ≠ 0 := by
    by_contra! h0; exact hc' (by simp [gl2EllOrbitalTerm, γ, hγ, h0])
  have _ : Fintype (QuadRamQuot F d 𝔫) := Fintype.ofFinite _; rw [quadRamConjAvg_eq_sum] at hq
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq; let g := q.out * u.out.1⁻¹
  have htr_v := (htr (g⁻¹ * diagEmb γ * g) (by convert hu using 2; dsimp [g]; group)).2
  rw [show ((g⁻¹ * diagEmb γ * g : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 0 0 v₀ +
      ((g⁻¹ * diagEmb γ * g : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 1 1 v₀ =
      (Matrix.trace ((g⁻¹ * diagEmb γ * g : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F))) v₀ by simp [Matrix.trace_fin_two],
    trace_inv_conj_gl2 g (diagEmb γ), show (Matrix.trace ((diagEmb γ : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F))) v₀ =
      algebraMap F (New.LocField v₀) (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) by simp only [Matrix.trace, Fin.sum_univ_two, FiniteAdeleRing.add_apply, map_add]; rfl] at htr_v
  intro h0; rw [h0, map_zero, map_zero] at htr_v; exact zero_ne_one htr_v

/-- Nonvanishing of `quadTwistedEllOrbitalTerm` for `charProjTestFn ⋆ qbcWordTestFnUp` at a
split `U_{v₀}`-word forces every matching `δ_F ∈ GL₂(F)` to have `tr δ_F ≠ 0`. -/
theorem tr_ne_zero_of_quadTwistedEllOrbitalTerm_ne_zero
    {d ℓ k : ℕ} (hk2 : 2 ≤ k) [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) → idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) {c : Quotient (quadTwistedConjSetoid F d 𝔫)}
    (hc : quadTwistedEllOrbitalTerm F d k 𝔫 (gl2Conv (K1 (quadExtLevel F d 𝔫))
      (charProjTestFn (quadExtLevel F d 𝔫) ψ rep₀) (qbcWordTestFnUp F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L)) c ≠ 0)
    {δ_F : GL (Fin 2) F} {h_conj : GL (Fin 2) (quadExtField F d)}
    (hconj : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F = h_conj * quadTwistedNormGL2 F d c.out * h_conj⁻¹) :
    Matrix.trace (δ_F : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩; let φ₀ := qbcWordTestFnUp F d ℓ k 𝔫 g₀ L
  have hφ₀ : IsGL2TestFn (K1 𝔫₀) φ₀ := isGL2TestFn_gl2ConvNonempty _ (isGL2TestFn_qbcGenTestFnUp F _ g₀.1)
    fun φ hφ ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; exact isGL2TestFn_qbcGenTestFnUp F _ a.1
  obtain ⟨q, hq⟩ : ∃ q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 c.out),
      gl2Conv (K1 𝔫₀) (charProjTestFn 𝔫₀ ψ rep₀) φ₀ (q.out⁻¹ * diagEmb c.out * quadSigmaGL2Adele F d q.out) ≠ 0 := by
    by_contra! h0; apply hc; dsimp only [quadTwistedEllOrbitalTerm]; split_ifs
    · dsimp only [𝔫₀, φ₀, g₀] at h0; simp only [h0, mul_zero, tsum_zero]
    · rfl
  have _ : Fintype (NarrowRayClassGroup 𝔫₀) := Fintype.ofFinite _; rw [gl2Conv_charProjTestFn_eq 𝔫₀ ψ rep₀ hφ₀] at hq
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hq)
  let s := primeToIdele 𝔫₀ (rep₀ c₀); let x := scalarGL s⁻¹ * (q.out⁻¹ * diagEmb c.out * quadSigmaGL2Adele F d q.out)
  have htr_x := (twisted_trUnitDetPos_qbcWordTestFnUp F hk2 h2 hσ 𝔫 hv₀_dvd hv₀ hg₀ L x (right_ne_zero_of_mul hc₀)).2
  have hw_dvd (w : New.FinPlace F₀) (hb : w.below F = v₀) : w.asIdeal ∣ 𝔫₀.1 := Ideal.dvd_iff_le.mpr
    (Ideal.map_le_iff_le_comap.mpr (by change 𝔫.1 ≤ (w.below F).asIdeal; rw [hb]; exact Ideal.dvd_iff_le.mp hv₀_dvd))
  have hs1 : (s : New.𝔸f F₀) w₁ = 1 := primeToIdele_apply_eq_one 𝔫₀ (rep₀ c₀) (hw_dvd w₁ hg₀.2.1)
  have hσs1 : quadSigmaAdele F d (s : New.𝔸f F₀) w₁ = 1 := by
    rw [quadSigmaAdele, New.adeleMap_apply _ hg₀.2.2.2.1, primeToIdele_apply_eq_one 𝔫₀ (rep₀ c₀) (hw_dvd w₂ hg₀.2.2.1), map_one]
  have hσ_sc : quadSigmaGL2Adele F d (scalarGL s⁻¹) * (q.out⁻¹ * diagEmb c.out * quadSigmaGL2Adele F d q.out) =
      (q.out⁻¹ * diagEmb c.out * quadSigmaGL2Adele F d q.out) * quadSigmaGL2Adele F d (scalarGL s⁻¹) := by
    rw [show quadSigmaGL2Adele F d (scalarGL s⁻¹) = scalarGL (Units.map (quadSigmaAdele F d).toMonoidHom s⁻¹) from
      Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2Adele, scalarGL]]; exact scalarGL_comm _ _
  have hx_norm : x * quadSigmaGL2Adele F d x = (scalarGL s)⁻¹ * (quadSigmaGL2Adele F d (scalarGL s))⁻¹ *
      (q.out⁻¹ * diagEmb (quadTwistedNormGL2 F d c.out) * q.out) := by
    rw [show x * quadSigmaGL2Adele F d x = scalarGL s⁻¹ * ((q.out⁻¹ * diagEmb c.out * quadSigmaGL2Adele F d q.out) *
        quadSigmaGL2Adele F d (scalarGL s⁻¹)) * quadSigmaGL2Adele F d (q.out⁻¹ * diagEmb c.out * quadSigmaGL2Adele F d q.out) by dsimp [x]; rw [map_mul]; group,
      ← hσ_sc]; simp only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb, quadSigmaGL2Adele_involutive F hσ, quadTwistedNormGL2]; group
  have heval : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (x * quadSigmaGL2Adele F d x) =
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (q.out⁻¹ * diagEmb (quadTwistedNormGL2 F d c.out) * q.out) := by
    have hsc1 : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (scalarGL s) = 1 :=
      Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [scalarGL]; exacts [hs1, hs1]
    have hsc2 : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (quadSigmaGL2Adele F d (scalarGL s)) = 1 :=
      Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2Adele, scalarGL]; exacts [hσs1, hσs1]
    rw [hx_norm, map_mul, map_mul, map_inv, map_inv, hsc1, hsc2, inv_one, one_mul, one_mul]
  have htr_c : Matrix.trace (quadTwistedNormGL2 F d c.out : Matrix (Fin 2) (Fin 2) F₀) =
      algebraMap F F₀ (Matrix.trace (δ_F : Matrix (Fin 2) (Fin 2) F)) := by
    rw [← show Matrix.trace ((Matrix.GeneralLinearGroup.map (algebraMap F F₀) δ_F : GL (Fin 2) F₀) : Matrix (Fin 2) (Fin 2) F₀) =
        algebraMap F F₀ (Matrix.trace (δ_F : Matrix (Fin 2) (Fin 2) F)) by simp [Matrix.trace_fin_two], hconj, trace_conj_gl2]
  rw [show ((x * quadSigmaGL2Adele F d x : GL (Fin 2) (New.𝔸f F₀)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀)) 0 0 w₁ +
      ((x * quadSigmaGL2Adele F d x : GL (Fin 2) (New.𝔸f F₀)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀)) 1 1 w₁ =
      Matrix.trace ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁)
        (x * quadSigmaGL2Adele F d x) : GL (Fin 2) (New.LocField w₁)) : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) by simp only [Matrix.trace_fin_two, Matrix.GeneralLinearGroup.map_apply]; rfl,
    heval, map_mul, map_mul, map_inv, trace_inv_conj_gl2 (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) q.out) _,
    show Matrix.trace ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (diagEmb (quadTwistedNormGL2 F d c.out)) :
        GL (Fin 2) (New.LocField w₁)) : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) =
      algebraMap F₀ (New.LocField w₁) (Matrix.trace (quadTwistedNormGL2 F d c.out : Matrix (Fin 2) (Fin 2) F₀)) by simp only [Matrix.trace_fin_two, Matrix.GeneralLinearGroup.map_apply, diagEmb, map_add]; rfl, htr_c] at htr_x
  intro h0; rw [h0, map_zero, map_zero, map_zero] at htr_x; exact zero_ne_one htr_x

end SupportHelpers
section ArchHelpers
/-- Conjugation into another field preserves the elliptic archimedean factor. -/
theorem arch_factor_eq_of_map_conj
    {F K : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field K] [Algebra F K] (k : ℕ)
    {δ₁ δ₂ : GL (Fin 2) F} {h : GL (Fin 2) K}
    (hconj : Matrix.GeneralLinearGroup.map (algebraMap F K) δ₂ = h * Matrix.GeneralLinearGroup.map (algebraMap F K) δ₁ * h⁻¹) :
    ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ₁ τ) + ellOrbital1D k (-ellAngle δ₁ τ)) =
      ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ₂ τ) + ellOrbital1D k (-ellAngle δ₂ τ)) := by
  have hinj := (algebraMap F K).injective
  have htr : Matrix.trace (δ₂ : Matrix (Fin 2) (Fin 2) F) = Matrix.trace (δ₁ : Matrix (Fin 2) (Fin 2) F) := hinj (by
    have h1 := congrArg (fun M : GL (Fin 2) K ↦ Matrix.trace M.1) hconj; rw [trace_conj_gl2] at h1; simpa [Matrix.trace_fin_two] using h1)
  have hdet : (δ₂.det : F) = (δ₁.det : F) := hinj (by
    have h1 := congrArg (fun M : GL (Fin 2) K ↦ M.det) hconj; rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h1
    simpa [Matrix.GeneralLinearGroup.map_det] using congrArg Units.val h1)
  exact Finset.prod_congr rfl fun τ _ ↦ by simp only [ellAngle, htr, hdet]

/-- Invariance of the elliptic archimedean factor under `GL₂(F)`-conjugation and central unit
multiplication in `gl2CenterUnitsIn 𝔫` for odd `k ≥ 3`. -/
theorem arch_factor_eq_of_conj_scalar
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {δ₁ δ₂ h : GL (Fin 2) F} (hδ₁ : IsTotallyImaginaryElliptic δ₁)
    {z : GL (Fin 2) F} (hz : z ∈ gl2CenterUnitsIn 𝔫) (hconj : h * δ₁ * h⁻¹ * z = δ₂) :
    ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ₁ τ) + ellOrbital1D k (-ellAngle δ₁ τ)) =
      ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ₂ τ) + ellOrbital1D k (-ellAngle δ₂ τ)) := by
  let δ₁' := h * δ₁ * h⁻¹
  have hδ₁' : IsTotallyImaginaryElliptic δ₁' := by simpa only [δ₁', inv_inv] using isTotallyImaginaryElliptic_conj hδ₁ h⁻¹
  have hang : ∀ τ : InfinitePlace F, ellAngle δ₁' τ = ellAngle δ₁ τ := fun τ ↦ by simpa only [δ₁', inv_inv] using ellAngle_conj h⁻¹ τ
  obtain ⟨ε, hz_eq, hεK⟩ := exists_ringUnit_of_mem_gl2CenterUnitsIn hz
  let a : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε; have hδ₂_eq : δ₂ = δ₁' * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by rw [← hconj, hz_eq]
  let S : Finset (InfinitePlace F) := Finset.univ.filter fun τ ↦ realEmb τ (a : F) < 0
  have hterm (τ : InfinitePlace F) :
      ellOrbital1D k (ellAngle δ₂ τ) + ellOrbital1D k (-ellAngle δ₂ τ) =
        (if τ ∈ S then (-1 : ℂ) ^ (k - 2) else 1) * (ellOrbital1D k (ellAngle δ₁' τ) + ellOrbital1D k (-ellAngle δ₁' τ)) := by
    have hD : 0 < realEmb τ (δ₁'.det : F) := by nlinarith [hδ₁' τ, sq_nonneg (realEmb τ (Matrix.trace (δ₁' : Matrix (Fin 2) (Fin 2) F)))]
    have htr2 : Matrix.trace (δ₂ : Matrix (Fin 2) (Fin 2) F) = (a : F) * Matrix.trace (δ₁' : Matrix (Fin 2) (Fin 2) F) := by
      rw [hδ₂_eq]; simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two]; ring
    have hdet2 : (δ₂.det : F) = (a : F) ^ 2 * (δ₁'.det : F) := by
      rw [hδ₂_eq, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val, mul_comm (δ₁'.det : F)]
    have hsqrt : Real.sqrt (realEmb τ (δ₂.det : F)) = |realEmb τ (a : F)| * Real.sqrt (realEmb τ (δ₁'.det : F)) := by
      rw [hdet2, map_mul, map_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have ha_ne : realEmb τ (a : F) ≠ 0 := (map_ne_zero (realEmb τ)).mpr a.ne_zero
    by_cases hneg : τ ∈ S
    · have hang2 : ellAngle δ₂ τ = Real.pi - ellAngle δ₁' τ := by
        simp only [ellAngle, htr2, map_mul, hsqrt, abs_of_neg (Finset.mem_filter.mp hneg).2]
        rw [show realEmb τ (a : F) * realEmb τ (Matrix.trace (δ₁' : Matrix (Fin 2) (Fin 2) F)) / (2 * (-realEmb τ (a : F) * Real.sqrt (realEmb τ (δ₁'.det : F)))) =
          -(realEmb τ (Matrix.trace (δ₁' : Matrix (Fin 2) (Fin 2) F)) / (2 * Real.sqrt (realEmb τ (δ₁'.det : F)))) by field_simp [ha_ne]]; exact Real.arccos_neg _
      rw [hang2, ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]; exact ellOrbital1D_add_neg_pi_sub hk3 (exists_conj_rotGL2_of_isTotallyImaginaryElliptic hδ₁' τ).1
    · have ha_pos : 0 < realEmb τ (a : F) := lt_of_le_of_ne (not_lt.mp fun h ↦ hneg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) ha_ne.symm
      rw [show ellAngle δ₂ τ = ellAngle δ₁' τ by simp only [ellAngle, htr2, map_mul, hsqrt, abs_of_pos ha_pos]; congr 1; field_simp [ha_ne],
        ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), one_mul]
  have heven : Even S.card := (pos_norm_rat_iff_even_neg (F := F) (S := S) (by exact_mod_cast ε.ne_zero)
    (fun τ ↦ by simp only [S, a, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).mp ((hZ ε hεK).resolve_right (Nat.not_even_iff_odd.mpr hk_odd))
  have hpow : (∏ τ : InfinitePlace F, (if τ ∈ S then (-1 : ℂ) ^ (k - 2) else 1)) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show (Finset.univ.filter (· ∈ S)).card = S.card from by congr 1; ext; simp, ← pow_mul]; exact (heven.mul_left (k - 2)).neg_one_pow
  simp_rw [hterm, Finset.prod_mul_distrib, hpow, one_mul, hang]

end ArchHelpers

end Lib.HilbertGalois
