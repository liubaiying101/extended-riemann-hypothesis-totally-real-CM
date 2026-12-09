module

public import Lib.BrumerStark.GroupRingForms.Conductor
public import Lib.BrumerStark.GroupRingForms.OddCongruence
public import Lib.BrumerStark.GroupRingForms.OddRingProps
public import Lib.BrumerStark.GroupRingForms.OrdinaryAlgebra
public import Lib.BrumerStark.GroupRingForms.QExpPrinciple
public import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Assembly of `EisensteinCongruenceDatum` from a Global Hecke Algebra

Supporting construction for `OddHeckeHom`: `assembleDatumFromHecke` localizes a global commutative
Hecke algebra `𝕋̃_glob` with annihilator ideal `I_ann` at the Eisenstein maximal ideal and
packages the result as an `EisensteinCongruenceDatum` (Dasgupta–Kakde (2023), Lemma 8.22,
Thm 8.23).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section OddHeckeHomHelper

variable {F : Type} [Field F] [NumberField F]

/-- For an idempotent `p`, `a ∈ (1 - p)` iff `p * a = 0`. -/
lemma mem_span_one_sub_iff_mul_eq_zero {A : Type*} [CommRing A] {p : A}
    (hp : p * p = p) (a : A) : a ∈ Ideal.span {1 - p} ↔ p * a = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ha ↦ ⟨a, ?_⟩⟩
  · calc p * a = p * ((1 - p) * b) := by rw [hb]
      _ = (p - p * p) * b := by ring
      _ = 0 := by rw [hp, sub_self, zero_mul]
  · calc a = (1 - p) * a + p * a := by ring
      _ = (1 - p) * a := by rw [ha, add_zero]

/-- The range of an algebra homomorphism `f` with `ker f = I` is a local ring whenever
`A ⧸ I` is. -/
lemma isLocalRing_subalgebra_range_of_ker_eq {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (I : Ideal A) [IsLocalRing (A ⧸ I)]
    (f : A →ₐ[R] B) (hker : RingHom.ker f.toRingHom = I) :
    IsLocalRing f.range := by
  have : Nontrivial f.range := ⟨⟨1, 0, fun h ↦ by
    have h1 : (1 : A) ∈ RingHom.ker f.toRingHom := by
      simpa [RingHom.mem_ker] using congrArg Subtype.val h
    rw [hker, ← Ideal.eq_top_iff_one] at h1
    exact Ideal.Quotient.nontrivial_iff.mp inferInstance h1⟩⟩
  let g : A ⧸ I →+* f.range := Ideal.Quotient.lift I f.rangeRestrict fun a ha ↦
    Subtype.ext (RingHom.mem_ker.mp (hker.symm ▸ ha))
  exact IsLocalRing.of_surjective' g fun ⟨_, x, hx⟩ ↦ ⟨Ideal.Quotient.mk I x, Subtype.ext hx⟩

/-- Assembles an `EisensteinCongruenceDatum` (DK Thm 8.23) from a reduced, finite,
`S.O`-torsion-free commutative `S.R`-algebra `Ttilde_glob` with Hecke operators `H_glob`
and an ideal `I_ann` such that `ker (S.R → Ttilde_glob ⧸ I_ann) = (x Θ^#)`, on whose
quotient the Eisenstein eigenvalue relations (108)–(109) and `U`-detection hold.

Proof sketch: `𝕋_glob := S.R[H_glob v]` maps onto `S.R ⧸ (x Θ^#)` (a local ring), giving a
maximal ideal `𝔐`; cut out by `e := idempotentAtMaximal ℓ 𝔐` and take
`Ttilde := idempotentFactor e`, through which `Ttilde_glob → Ttilde_glob ⧸ I_ann` factors. -/
def assembleDatumFromHecke {ℓ : ℕ} [Fact ℓ.Prime]
    {H : Type} [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) [IsLocalRing S.R] [IsNoetherianRing S.R] [Module.Finite ℤ_[ℓ] S.R]
    [Module.Finite S.O S.R]
    {m k : ℕ} (hk : 1 < k) (hk_cong : (ℓ - 1) * ℓ ^ m ∣ k - 1)
    {x : S.R} (hx_nzd : x ∈ S.R⁰) (hJ_ne_top : Ideal.span {x * S.Θ} ≠ ⊤)
    {Ttilde_glob : Type} [CommRing Ttilde_glob] [Algebra S.O Ttilde_glob]
    [Algebra S.R Ttilde_glob] [IsScalarTower S.O S.R Ttilde_glob]
    (hRed_glob : IsReduced Ttilde_glob) [Module.Finite S.R Ttilde_glob]
    [Module.Finite S.O Ttilde_glob] (hTF_glob : Module.IsTorsionFree S.O Ttilde_glob)
    (H_glob : HeightOneSpectrum (𝓞 F) → Ttilde_glob)
    (I_ann : Ideal Ttilde_glob)
    (hker_W : RingHom.ker (algebraMap S.R (Ttilde_glob ⧸ I_ann)) = Ideal.span {x * S.Θ})
    (hφ_T_glob : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
      Ideal.Quotient.mkₐ S.R I_ann (H_glob v) = algebraMap S.R (Ttilde_glob ⧸ I_ann)
        ((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v))
    (hφ_U_glob : ∀ v ∈ S.Sram, Ideal.Quotient.mkₐ S.R I_ann (H_glob v) = 1)
    (hU_det_glob : ∀ y : S.R,
      (∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))) *
        algebraMap S.R Ttilde_glob y ∈ I_ann →
      y ∈ Ideal.span {S.Θ}) :
    EisensteinCongruenceDatum ℓ F H S.D S.Sram S.O S.G' S.χ
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) S.Θ_sharp) m := by
  classical
  let J : Ideal S.R := Ideal.span {x * S.Θ}
  let W := Ttilde_glob ⧸ I_ann
  let φ_glob : Ttilde_glob →ₐ[S.R] W := Ideal.Quotient.mkₐ S.R I_ann
  let Sgood : Set (HeightOneSpectrum (𝓞 F)) := {w | w ∉ S.D.T ∧ (ℓ : 𝓞 F) ∉ w.asIdeal}
  let T_glob : Subalgebra S.R Ttilde_glob :=
    Algebra.adjoin S.R ((H_glob '' Sgood) ∪ (H_glob '' (S.Sram : Set (HeightOneSpectrum (𝓞 F)))))
  letI : Algebra ℤ_[ℓ] T_glob := Algebra.compHom T_glob (algebraMap ℤ_[ℓ] S.R)
  haveI : IsScalarTower ℤ_[ℓ] S.R T_glob :=
    ⟨fun a b c ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        RingHom.map_mul, mul_assoc]
      rfl⟩
  haveI : Module.Finite S.R T_glob := Module.Finite.of_injective T_glob.val.toLinearMap Subtype.val_injective
  haveI : Module.Finite ℤ_[ℓ] T_glob := Module.Finite.trans S.R T_glob
  have hW_range : ∀ t ∈ T_glob, φ_glob t ∈ Set.range (algebraMap S.R W) := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem _ h =>
      rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨_, (hφ_T_glob v hv.1 hv.2).symm⟩
      · exact ⟨1, by rw [RingHom.map_one, hφ_U_glob v hv]⟩
    | algebraMap r => exact ⟨r, AlgHom.commutes φ_glob r⟩
    | add _ _ _ _ ha hb =>
      rcases ha with ⟨a, ha⟩; rcases hb with ⟨b, hb⟩
      exact ⟨a + b, by rw [RingHom.map_add, ha, hb]; exact (φ_glob.map_add _ _).symm⟩
    | mul _ _ _ _ ha hb =>
      rcases ha with ⟨a, ha⟩; rcases hb with ⟨b, hb⟩
      exact ⟨a * b, by rw [RingHom.map_mul, ha, hb]; exact (φ_glob.map_mul _ _).symm⟩
  haveI : Nontrivial (S.R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  haveI : IsLocalRing (S.R ⧸ J) := isLocalRing_quotient_of_isLocalRing J
  let ι : S.R ⧸ J →+* W := Ideal.Quotient.lift J (algebraMap S.R W) (fun _ h ↦ hker_W.ge h)
  have hι_inj : Function.Injective ι := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change algebraMap S.R W r = 0 at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_W.le hz)
  have hrange_ι : ∀ t : T_glob, ∃ z : S.R ⧸ J, ι z = φ_glob t.1 := fun t ↦ by
    obtain ⟨r, hr⟩ := hW_range t.1 t.2
    exact ⟨Ideal.Quotient.mk J r, hr⟩
  let ψ_bar : T_glob →+* S.R ⧸ J :=
    { toFun := fun t ↦ (hrange_ι t).choose
      map_one' := hι_inj (by
        rw [(hrange_ι 1).choose_spec, Subalgebra.coe_one, RingHom.map_one]
        exact φ_glob.map_one)
      map_mul' := fun a b ↦ hι_inj (by
        rw [(hrange_ι (a * b)).choose_spec, RingHom.map_mul, (hrange_ι a).choose_spec,
          (hrange_ι b).choose_spec, Subalgebra.coe_mul]
        exact φ_glob.map_mul a.1 b.1)
      map_zero' := hι_inj (by
        rw [(hrange_ι 0).choose_spec, Subalgebra.coe_zero, RingHom.map_zero]
        exact φ_glob.map_zero)
      map_add' := fun a b ↦ hι_inj (by
        rw [(hrange_ι (a + b)).choose_spec, RingHom.map_add, (hrange_ι a).choose_spec,
          (hrange_ι b).choose_spec, Subalgebra.coe_add]
        exact φ_glob.map_add a.1 b.1) }
  have hψ_spec : ∀ t : T_glob, ι (ψ_bar t) = φ_glob t.1 := fun t ↦ (hrange_ι t).choose_spec
  have hψ_surj : Function.Surjective ψ_bar := fun z ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨algebraMap S.R T_glob r, hι_inj ?_⟩
    rw [hψ_spec]
    change φ_glob (algebraMap S.R Ttilde_glob r) = algebraMap S.R W r
    exact AlgHom.commutes φ_glob r
  let π : T_glob →+* IsLocalRing.ResidueField (S.R ⧸ J) :=
    (IsLocalRing.residue (S.R ⧸ J)).comp ψ_bar
  let 𝔐 : Ideal T_glob := RingHom.ker π
  have h𝔐 : 𝔐.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective π (IsLocalRing.residue_surjective.comp hψ_surj)
  let e : T_glob := idempotentAtMaximal ℓ 𝔐 h𝔐
  obtain ⟨he_idem, he_nmem, _⟩ := idempotentAtMaximal_spec (p := ℓ) 𝔐 h𝔐
  let e_tilde : Ttilde_glob := e.1
  have he_tilde : e_tilde * e_tilde = e_tilde := congrArg Subtype.val he_idem
  have hψ_e : ψ_bar e = 1 := by
    refine map_idempotent_eq_one_of_isLocalRing ψ_bar he_idem ?_
    intro h0
    apply he_nmem
    change IsLocalRing.residue (S.R ⧸ J) (ψ_bar e) = 0
    rw [h0, map_zero]
  have hφ_e : φ_glob e_tilde = 1 := by
    have h := congrArg ι hψ_e
    rw [hψ_spec, RingHom.map_one] at h
    exact h
  let Ttilde := idempotentFactor e_tilde
  letI : CommRing Ttilde := Ideal.Quotient.commRing _
  letI : Algebra S.O Ttilde := Ideal.Quotient.algebra S.O
  letI : Algebra S.R Ttilde := Ideal.Quotient.algebra S.R
  haveI : IsScalarTower S.O S.R Ttilde := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (IsScalarTower.algebraMap_eq S.O S.R Ttilde_glob) a)
  let toTtilde : T_glob →ₐ[S.R] Ttilde :=
    (Ideal.Quotient.mkₐ S.R (Ideal.span {1 - e_tilde})).comp T_glob.val
  let Tsub : Subalgebra S.R Ttilde := toTtilde.range
  have hker_toTtilde : RingHom.ker toTtilde.toRingHom = Ideal.span {1 - e} := by
    ext t
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
      Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_one_sub_iff_mul_eq_zero he_tilde, mem_span_one_sub_iff_mul_eq_zero he_idem]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hloc_and_comp := isLocalRing_and_complete_idempotentFactor (p := ℓ) 𝔐 h𝔐
  haveI : IsLocalRing (idempotentFactor e) := hloc_and_comp.choose
  haveI : IsLocalRing Tsub :=
    isLocalRing_subalgebra_range_of_ker_eq (Ideal.span {1 - e}) toTtilde hker_toTtilde
  letI : Algebra ℤ_[ℓ] Tsub := Algebra.compHom Tsub (algebraMap ℤ_[ℓ] S.R)
  haveI : IsScalarTower ℤ_[ℓ] S.R Tsub :=
    ⟨fun a b c ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        RingHom.map_mul, mul_assoc]
      rfl⟩
  haveI : Module.Finite S.R Tsub := Module.Finite.of_injective Tsub.val.toLinearMap Subtype.val_injective
  haveI : Module.Finite ℤ_[ℓ] Tsub := Module.Finite.trans S.R Tsub
  let φ : Ttilde →ₐ[S.R] W := Ideal.Quotient.liftₐ (Ideal.span {1 - e_tilde}) φ_glob (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨b, rfl⟩
    rw [map_mul, map_sub, map_one, hφ_e, sub_self, zero_mul])
  let T_op : HeightOneSpectrum (𝓞 F) → Ttilde := fun v ↦ Ideal.Quotient.mk _ (H_glob v)
  exact {
    k := k
    one_lt_k := hk
    k_cong := hk_cong
    x := x
    x_mem_nonZeroDivisors := hx_nzd
    Ttilde := Ttilde
    isReduced := (isReduced_and_torsionFree_idempotentFactor (O := S.O) he_tilde).1 hRed_glob
    finite := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ S.O (Ideal.span {1 - e_tilde})).toLinearMap Ideal.Quotient.mk_surjective
    torsionFree := (isReduced_and_torsionFree_idempotentFactor (O := S.O) he_tilde).2 hTF_glob
    Tsub := Tsub
    isAdicComplete_Tsub := IsAdicComplete.of_finite_of_isLocalRing ℤ_[ℓ] Tsub
    T := T_op
    U := T_op
    T_mem := fun v hvT hvℓ ↦ ⟨⟨H_glob v, Algebra.subset_adjoin (Or.inl ⟨v, ⟨hvT, hvℓ⟩, rfl⟩)⟩, rfl⟩
    U_mem := fun v hv ↦ ⟨⟨H_glob v, Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩)⟩, rfl⟩
    Pprime := oddPprime S
    mem_Pprime := mem_oddPprime S
    W := W
    φ := φ
    φ_surjective := fun w ↦ by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact ⟨Ideal.Quotient.mk _ t, rfl⟩
    ker_algebraMap := hker_W
    φ_Tsub := fun t ⟨g, hg⟩ ↦ by rw [← hg]; exact hW_range g.1 g.2
    φ_U := fun v hv ↦ hφ_U_glob v hv
    φ_T := fun v hvT hvℓ ↦ hφ_T_glob v hvT hvℓ
    U_detects := fun y hy ↦ by
      refine hU_det_glob y ?_
      have hprod_map : φ (∏ v ∈ oddPprime S, (T_op v - algebraMap S.R Ttilde (diamondChar F H S.R v))) =
          Ideal.Quotient.mk I_ann
            (∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))) := by
        rw [map_prod, map_prod (Ideal.Quotient.mk I_ann)]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hsub : φ (T_op v - algebraMap S.R Ttilde (diamondChar F H S.R v)) =
            φ (T_op v) - φ (algebraMap S.R Ttilde (diamondChar F H S.R v)) := φ.map_sub _ _
        rw [hsub, φ.commutes]
        rfl
      have hφ_eq : φ (∏ v ∈ oddPprime S, (T_op v - algebraMap S.R Ttilde (diamondChar F H S.R v))) *
          algebraMap S.R W y =
          Ideal.Quotient.mk I_ann
            ((∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))) *
              algebraMap S.R Ttilde_glob y) := by
        rw [hprod_map]
        exact ((Ideal.Quotient.mk I_ann).map_mul _ _).symm
      rw [hφ_eq, Ideal.Quotient.eq_zero_iff_mem] at hy
      exact hy }

end OddHeckeHomHelper

end Lib.BrumerStark
