module

public import Lib.Adelic.QuotientMeasure.Basic
public import Lib.HilbertGalois.Quaternion.Existence
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Minkowski geometry-of-numbers and adelic box helpers

Provides `genIndex_eq_inv_finIdeleNorm`, the commensurable-lattice Minkowski convex-body lemma
`exists_ne_zero_mem_of_finite_index`, dense-comap relative-index preservation, and the scaled
integral box `quatBoxSet D d hd` used in `CompactCover.lean` and `ClassNumber.lean`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

lemma genIndex_eq_inv_finIdeleNorm (y : (New.𝔸f F)ˣ) :
    New.genIndex (y : New.𝔸f F) = (finIdeleNorm y)⁻¹ := by
  have hy_int (z : (New.𝔸f F)ˣ) (hz : (z : New.𝔸f F) ∈ New.Ô F) :
      New.genIndex (z : New.𝔸f F) = (finIdeleNorm z)⁻¹ := by
    rw [New.genIndex_eq_card New.isOpen_Ô New.isCompact_Ô hz z.isUnit]
    have hmem (x : New.𝔸f F) : x ∈ integralAdeles (𝓞 F) F ↔ x ∈ New.Ô F := by
      rw [mem_integralAdeles, New.mem_Ô]; exact forall_congr' fun _ ↦ by rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    let e : New.Ô F ≃+* integralAdeles (𝓞 F) F :=
      { toFun x := ⟨x.1, (hmem x.1).mpr x.2⟩, invFun x := ⟨x.1, (hmem x.1).mp x.2⟩,
        left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl }
    have hz' : z ∈ integralFiniteIdeles (𝓞 F) F := mem_integralFiniteIdeles.mpr ((hmem z).mpr hz)
    let I := toIntegralIdeal ⟨z, hz'⟩
    have hspan : Ideal.span {(e : New.Ô F →+* integralAdeles (𝓞 F) F) ⟨(z : New.𝔸f F), hz⟩} = completedIdeal F I.1 := by
      ext w
      rw [Ideal.mem_span_singleton, ← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (nonZeroDivisors.ne_zero I.2),
        show FractionalIdeal.mk0 F I = toFractionalIdeal z from Units.ext (by simp [I]),
        mem_finiteAdelicIdeal_iff z rfl]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hw ↦ ⟨⟨_, hw⟩, Subtype.ext ?_⟩⟩
      · have hw : (w : New.𝔸f F) = (z : New.𝔸f F) * (r : New.𝔸f F) := congrArg Subtype.val hr
        rw [hw, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; exact r.2
      · change (w : New.𝔸f F) = (z : New.𝔸f F) * ((z⁻¹ : (New.𝔸f F)ˣ).val * (w : New.𝔸f F))
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hcard : Nat.card (New.Ô F ⧸ Ideal.span {(⟨z, hz⟩ : New.Ô F)}) = Ideal.absNorm I.1 := by
      rw [Nat.card_congr (Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton])).toEquiv,
        hspan, ← Submodule.cardQuot_apply, cardQuot_completedIdeal F (nonZeroDivisors.ne_zero I.2), Ideal.absNorm_apply]
    rw [hcard, finIdeleNorm, inv_inv]
    have habs : (FractionalIdeal.absNorm (toFractionalIdeal z : FractionalIdeal (𝓞 F)⁰ F) : ℝ) = (Ideal.absNorm I.1 : ℝ) := by
      rw [← coe_toIntegralIdeal ⟨z, hz'⟩, FractionalIdeal.coeIdeal_absNorm]; simp [I]
    exact habs.symm
  obtain ⟨N, hN, hyN⟩ := New.exists_forall_mul_mem_Ô ![y.val]
  let uN : (New.𝔸f F)ˣ := Units.map (algebraMap F (New.𝔸f F)).toMonoidHom (Units.mk0 (N : F) (Nat.cast_ne_zero.mpr hN))
  have huN_mem : (uN : New.𝔸f F) ∈ New.Ô F := by simp [uN]
  have huy_mem : ((uN * y : (New.𝔸f F)ˣ) : New.𝔸f F) ∈ New.Ô F := by simpa [uN] using hyN 0
  have h1 := hy_int uN huN_mem; have h2 := hy_int (uN * y) huy_mem
  rw [Units.val_mul, map_mul, finIdeleNorm_mul, mul_inv, h1] at h2
  exact mul_left_cancel₀ (inv_ne_zero (finIdeleNorm_pos uN).ne') h2

open scoped Pointwise in
lemma exists_ne_zero_mem_of_finite_index {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {Λ₁ Λ₂ : AddSubgroup E} {F₁ s : Set E} (fund₁ : MeasureTheory.IsAddFundamentalDomain Λ₁ F₁ μ)
    [Countable Λ₁] [Countable Λ₂] (hm₁ : Λ₂.relIndex Λ₁ ≠ 0) (hm₂ : Λ₁.relIndex Λ₂ ≠ 0)
    (hsymm : ∀ x ∈ s, -x ∈ s) (hconv : Convex ℝ s) (hs_open : IsOpen s)
    (hvol : μ F₁ * (Λ₂.relIndex Λ₁ : ENNReal) * 2 ^ Module.finrank ℝ E < μ s * (Λ₁.relIndex Λ₂ : ENNReal)) :
    ∃ x ≠ 0, ((x : Λ₂) : E) ∈ s := by
  let Λ₀ := Λ₁ ⊓ Λ₂; let Q₁ := Λ₁ ⧸ Λ₂.addSubgroupOf Λ₁; let Q₂ := Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂
  have : Finite Q₁ := AddSubgroup.index_ne_zero_iff_finite.mp hm₁
  have : Finite Q₂ := AddSubgroup.index_ne_zero_iff_finite.mp hm₂
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁; let _ : Fintype Q₂ := Fintype.ofFinite Q₂
  let r₁ : Q₁ → Λ₁ := Quotient.out; let r₂ : Q₂ → Λ₂ := Quotient.out
  let F₀ : Set E := ⋃ q : Q₁, (r₁ q : E) +ᵥ F₁
  have hq₁_inj : ∀ g₁ g₂ : Λ₀, ∀ q₁ q₂ : Q₁, (g₁ : E) + (r₁ q₁ : E) = (g₂ : E) + (r₁ q₂ : E) → g₁ = g₂ ∧ q₁ = q₂ := by
    intro g₁ g₂ q₁ q₂ heq
    have hsub_eq : -(r₁ q₁ : E) + (r₁ q₂ : E) = (g₁ : E) - (g₂ : E) := by
      rw [neg_add_eq_sub, sub_eq_iff_eq_add', eq_comm, ← sub_eq_iff_eq_add.mpr heq]; abel
    have hdiff : -r₁ q₁ + r₁ q₂ ∈ Λ₂.addSubgroupOf Λ₁ := by
      rw [AddSubgroup.mem_addSubgroupOf]
      change -(r₁ q₁ : E) + (r₁ q₂ : E) ∈ Λ₂
      rw [hsub_eq]; exact sub_mem g₁.2.2 g₂.2.2
    have hq : q₁ = q₂ := by
      have hm := QuotientAddGroup.eq.mpr hdiff
      simpa [r₁, Quotient.out_eq] using hm
    subst hq; exact ⟨Subtype.ext (add_right_cancel heq), rfl⟩
  have hcov' : ⋃ g : Λ₀, (g : E) +ᵥ F₀ = ⋃ y : Λ₁, (y : E) +ᵥ F₁ := by
    ext z; simp only [Set.mem_iUnion, F₀, Set.mem_vadd_set]; constructor
    · rintro ⟨g, w, ⟨q, f, hf, rfl⟩, rfl⟩
      exact ⟨⟨g.1, g.2.1⟩ + r₁ q, f, hf, by simp only [AddSubgroup.coe_add, ← vadd_vadd]⟩
    · rintro ⟨y, f, hf, rfl⟩; let q : Q₁ := QuotientAddGroup.mk y
      have hdiff : y - r₁ q ∈ Λ₂.addSubgroupOf Λ₁ := by
        simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp (Quotient.out_eq q : QuotientAddGroup.mk (r₁ q) = QuotientAddGroup.mk y)
      refine ⟨⟨(y : E) - (r₁ q : E), Λ₁.sub_mem y.2 (r₁ q).2, hdiff⟩,
        (r₁ q : E) +ᵥ f, ⟨q, f, hf, rfl⟩, ?_⟩
      change ((y : E) - (r₁ q : E)) + ((r₁ q : E) + f) = (y : E) + f; abel
  have fund₀ : MeasureTheory.IsAddFundamentalDomain Λ₀ F₀ μ :=
    { nullMeasurableSet := MeasureTheory.NullMeasurableSet.iUnion fun q ↦ fund₁.nullMeasurableSet.vadd _
      ae_covers := fund₁.ae_covers.mono fun z ⟨y, hy⟩ ↦ by
        have hmem : z ∈ ⋃ u : Λ₁, (u : E) +ᵥ F₁ := Set.mem_iUnion.mpr ⟨-y, by
          rw [Set.mem_vadd_set]; exact ⟨(y : E) +ᵥ z, hy, by simp [vadd_eq_add]⟩⟩
        rw [← hcov', Set.mem_iUnion] at hmem; obtain ⟨g, hg⟩ := hmem
        rw [Set.mem_vadd_set] at hg; obtain ⟨f, hf, hfeq⟩ := hg
        refine ⟨-g, ?_⟩
        change (-(g : E)) + z ∈ F₀
        rwa [← hfeq, vadd_eq_add, neg_add_cancel_left]
      aedisjoint := fun g₁ g₂ hne ↦ by
        rw [Function.onFun,
          show g₁ +ᵥ F₀ = ⋃ q : Q₁, ((g₁ : E) + (r₁ q : E)) +ᵥ F₁ by ext; simp [F₀, Set.mem_vadd_set, add_assoc]; rfl,
          show g₂ +ᵥ F₀ = ⋃ q : Q₁, ((g₂ : E) + (r₁ q : E)) +ᵥ F₁ by ext; simp [F₀, Set.mem_vadd_set, add_assoc]; rfl]
        refine MeasureTheory.AEDisjoint.iUnion_left_iff.mpr fun q₁ ↦
          MeasureTheory.AEDisjoint.iUnion_right_iff.mpr fun q₂ ↦ ?_
        have hne' : (⟨g₁.1, g₁.2.1⟩ + r₁ q₁ : Λ₁) ≠ ⟨g₂.1, g₂.2.1⟩ + r₁ q₂ := fun heq ↦
          hne (hq₁_inj g₁ g₂ q₁ q₂ (congrArg Subtype.val heq)).1
        exact fund₁.aedisjoint hne' }
  have hF₀ : μ F₀ = μ F₁ * (Λ₂.relIndex Λ₁ : ENNReal) := by
    rw [MeasureTheory.measure_iUnion₀ (fun q₁ q₂ hq ↦ by
      have hne : r₁ q₁ ≠ r₁ q₂ := fun heq ↦ hq (by have := congrArg (QuotientAddGroup.mk : Λ₁ → Q₁) heq; simpa [r₁, Quotient.out_eq] using this)
      exact fund₁.aedisjoint hne) fun q ↦ fund₁.nullMeasurableSet.vadd _]
    rw [tsum_fintype]; simp_rw [MeasureTheory.measure_vadd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, mul_comm]; rfl
  let S₂ := (2⁻¹ : ℝ) • s
  have hS₂_open : IsOpen S₂ :=
    (Homeomorph.smul (Units.mk0 (2⁻¹ : ℝ) (inv_ne_zero (two_ne_zero' ℝ)))).isOpenMap s hs_open
  have hS₂_meas : MeasureTheory.NullMeasurableSet S₂ μ := hS₂_open.measurableSet.nullMeasurableSet
  have hS₂_vol : μ F₀ < μ S₂ * (Λ₁.relIndex Λ₂ : ENNReal) := by
    rw [hF₀, ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (Module.finrank ℝ E) (two_ne_zero' _)) (by finiteness)]
    have hsmul := MeasureTheory.Measure.addHaar_smul μ (2⁻¹ : ℝ) s
    rw [abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat] at hsmul
    calc μ F₁ * (Λ₂.relIndex Λ₁ : ENNReal) * 2 ^ Module.finrank ℝ E
        < μ s * (Λ₁.relIndex Λ₂ : ENNReal) := hvol
      _ = μ s * ((2 : ENNReal)⁻¹ * 2) ^ Module.finrank ℝ E * (Λ₁.relIndex Λ₂ : ENNReal) := by
          rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
      _ = μ S₂ * (Λ₁.relIndex Λ₂ : ENNReal) * 2 ^ Module.finrank ℝ E := by
          rw [hsmul, mul_pow]; ring
  let A (p : Q₂ × Λ₀) : Set E := (p.2 +ᵥ ((r₂ p.1 : E) +ᵥ S₂)) ∩ F₀
  have : Countable Λ₀ := Function.Injective.countable (f := fun g : Λ₀ ↦ (⟨g.1, g.2.1⟩ : Λ₁))
    fun _ _ h ↦ Subtype.ext (congrArg (fun u : Λ₁ ↦ (u : E)) h)
  have : Countable Q₂ := Finite.to_countable
  have hnot_disj : ∃ p₁ p₂ : Q₂ × Λ₀, p₁ ≠ p₂ ∧ ¬Disjoint (A p₁) (A p₂) := by
    by_contra! hdisj
    have hsum : ∑' p : Q₂ × Λ₀, μ (A p) = μ S₂ * (Λ₁.relIndex Λ₂ : ENNReal) := by
      rw [tsum_prod' (f := fun p : Q₂ × Λ₀ ↦ μ (A p)), tsum_fintype]
      have hfib (q : Q₂) : (∑' g : Λ₀, μ (A (q, g))) = μ S₂ := by
        simpa [A, MeasureTheory.measure_vadd] using (fund₀.measure_eq_tsum ((r₂ q : E) +ᵥ S₂)).symm
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, mul_comm]; rfl
    have hle : ∑' p : Q₂ × Λ₀, μ (A p) ≤ μ F₀ := by
      rw [← MeasureTheory.measure_iUnion₀ (fun p₁ p₂ hp ↦ (hdisj p₁ p₂ hp).aedisjoint)
        fun p ↦ (hS₂_meas.vadd _ |>.vadd _).inter fund₀.nullMeasurableSet]
      exact MeasureTheory.measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
    exact not_lt_of_ge hle (hsum ▸ hS₂_vol)
  obtain ⟨⟨q₁, g₁⟩, ⟨q₂, g₂⟩, hpne, hnd⟩ := hnot_disj
  obtain ⟨z, ⟨hz₁, _⟩, ⟨hz₂, _⟩⟩ := Set.not_disjoint_iff.mp hnd
  change z ∈ (g₁ : E) +ᵥ ((r₂ q₁ : E) +ᵥ S₂) at hz₁
  change z ∈ (g₂ : E) +ᵥ ((r₂ q₂ : E) +ᵥ S₂) at hz₂
  rw [vadd_vadd, Set.mem_vadd_set] at hz₁ hz₂
  obtain ⟨v, hv, hvw₁⟩ := hz₁; obtain ⟨w, hw, hvw₂⟩ := hz₂
  have hne : (⟨g₁.1, g₁.2.2⟩ + r₂ q₁ : Λ₂) ≠ ⟨g₂.1, g₂.2.2⟩ + r₂ q₂ := fun heq ↦ by
    have hq : q₁ = q₂ := by
      have hg₁ : (QuotientAddGroup.mk ⟨g₁.1, g₁.2.2⟩ : Q₂) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]; exact g₁.2.1
      have hg₂ : (QuotientAddGroup.mk ⟨g₂.1, g₂.2.2⟩ : Q₂) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]; exact g₂.2.1
      have hmk := congrArg (QuotientAddGroup.mk : Λ₂ → Q₂) heq
      rw [QuotientAddGroup.mk_add, hg₁, zero_add, QuotientAddGroup.mk_add, hg₂, zero_add] at hmk
      simpa [r₂, Quotient.out_eq] using hmk
    subst hq; exact hpne (Prod.ext rfl (Subtype.ext (by simpa using congrArg Subtype.val heq)))
  refine ⟨(⟨g₁.1, g₁.2.2⟩ + r₂ q₁) - (⟨g₂.1, g₂.2.2⟩ + r₂ q₂), sub_ne_zero.mpr hne, ?_⟩
  obtain ⟨v', hv', rfl⟩ := hv; obtain ⟨w', hw', rfl⟩ := hw
  have hsub : ((⟨g₁.1, g₁.2.2⟩ + r₂ q₁ - (⟨g₂.1, g₂.2.2⟩ + r₂ q₂) : Λ₂) : E) = (2⁻¹ : ℝ) • w' + (2⁻¹ : ℝ) • (-v') := by
    have h1 : ((g₁ : E) + (r₂ q₁ : E)) + (2⁻¹ : ℝ) • v' = ((g₂ : E) + (r₂ q₂ : E)) + (2⁻¹ : ℝ) • w' := by
      simpa [vadd_eq_add, add_assoc] using hvw₁.trans hvw₂.symm
    have h2 : (2⁻¹ : ℝ) • w' = (g₁ : E) + (r₂ q₁ : E) + (2⁻¹ : ℝ) • v' - ((g₂ : E) + (r₂ q₂ : E)) :=
      eq_sub_of_add_eq (by rw [add_comm, ← h1])
    rw [AddSubgroup.coe_sub, AddSubgroup.coe_add, AddSubgroup.coe_add, smul_neg, ← sub_eq_add_neg,
      sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, h2]; abel
  rw [hsub]
  exact hconv hw' (hsymm _ hv') (by norm_num) (by norm_num) (by norm_num)

lemma isValuationPair_Ô (F : Type*) [Field F] [NumberField F] : New.IsValuationPair (New.Ô F) := by
  classical
  intro a b; let S : Set (New.FinPlace F) := {w | Valued.v (a w) ≤ Valued.v (b w)}
  refine ⟨⟨New.idem S, New.idem_mem_Ô S⟩, DFunLike.ext _ _ fun w ↦ by simp [New.idem_apply], ?_⟩
  change New.Ô F ∙ a ⊔ New.Ô F ∙ b ≤ New.Ô F ∙ (a - New.idem S * (a - b))
  simpa [New.exists_eq_mul_iff_v_le] using forall_and.1 fun w ↦ by by_cases hw : Valued.v (a w) ≤ Valued.v (b w) <;> simp [S, hw, le_of_not_ge]

lemma relIndex_comap_denseRange {ι : (Fin 4 → F) →+ (Fin 4 → New.𝔸f F)} (hι_dense : DenseRange ι)
    (A B : AddSubgroup (Fin 4 → New.𝔸f F)) (hA : IsOpen (A : Set (Fin 4 → New.𝔸f F)))
    (hB : IsOpen (B : Set (Fin 4 → New.𝔸f F))) :
    (B.comap ι).relIndex (A.comap ι) = B.relIndex A := by
  let f : A.comap ι →+ A :=
    { toFun x := ⟨ι x.1, x.2⟩, map_zero' := Subtype.ext (map_zero ι), map_add' _ _ := Subtype.ext (map_add ι _ _) }
  have hf_coe (u : A.comap ι) : ((f u : A) : Fin 4 → New.𝔸f F) = ι u.1 := rfl
  let φ : A.comap ι →+ A ⧸ (A ⊓ B).addSubgroupOf A := (QuotientAddGroup.mk' ((A ⊓ B).addSubgroupOf A)).comp f
  have hker : ((A ⊓ B).comap ι).addSubgroupOf (A.comap ι) ≤ φ.ker := fun x hx ↦ by
    rw [AddMonoidHom.mem_ker]; dsimp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]; exact ⟨x.2, hx.2⟩
  let ψ := QuotientAddGroup.lift _ φ hker
  have hinj : Function.Injective ψ := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun x y hxy ↦ ?_) hxy
    apply QuotientAddGroup.eq.mpr
    have hmem := QuotientAddGroup.eq.mp hxy
    have hB' : -ι x.1 + ι y.1 ∈ B := by simpa [φ, AddSubgroup.mem_addSubgroupOf, ← map_sub, hf_coe] using hmem
    exact ⟨by simpa [map_add, map_neg] using A.add_mem (A.neg_mem x.2) y.2,
      by simpa [map_add, map_neg] using hB'⟩
  have hsurj : Function.Surjective ψ := by
    intro q
    refine Quotient.inductionOn q (fun ⟨a, ha⟩ ↦ ?_)
    obtain ⟨x, hx⟩ := hι_dense.exists_mem_open ((hA.inter hB).preimage (continuous_id.sub (continuous_const (y := a))))
      ⟨a, by simp only [Set.mem_preimage, Pi.sub_apply, id_eq, sub_self]; exact (A ⊓ B).zero_mem⟩
    have hxAB : ι x - a ∈ A ⊓ B := hx
    have hxA : ι x ∈ A := by simpa using A.add_mem hxAB.1 ha
    refine ⟨QuotientAddGroup.mk ⟨x, hxA⟩, ?_⟩
    rw [QuotientAddGroup.lift_mk]; apply QuotientAddGroup.eq.mpr
    have hneg := (A ⊓ B).neg_mem hxAB
    exact ⟨A.add_mem (A.neg_mem hxA) ha, by simpa [φ, hf_coe, sub_eq_add_neg, add_comm] using hneg.2⟩
  have hinf (X Y : AddSubgroup (Fin 4 → New.𝔸f F)) : (X ⊓ Y).addSubgroupOf X = Y.addSubgroupOf X := by ext z; simp
  have hinf_c : ((A ⊓ B).comap ι).addSubgroupOf (A.comap ι) = (B.comap ι).addSubgroupOf (A.comap ι) := by
    ext z; simp [AddSubgroup.mem_addSubgroupOf]; exact fun _ ↦ z.2
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.index, AddSubgroup.index, ← hinf A B, ← hinf_c]
  exact Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)

def quatScaleEquiv (D : QuatAlg F) (d : 𝓞 F) (hd : d ≠ 0) :
    (Fin 4 → New.𝔸f F) ≃ₗ[New.𝔸f F] D.AdelicRing where
  toFun c := ⟨c 0, (d : New.𝔸f F) * c 1, (d : New.𝔸f F) * c 2, (d : New.𝔸f F) ^ 2 * c 3⟩
  invFun x := ![x.re, algebraMap F (New.𝔸f F) (d : F)⁻¹ * x.imI,
    algebraMap F (New.𝔸f F) (d : F)⁻¹ * x.imJ, algebraMap F (New.𝔸f F) ((d : F) ^ 2)⁻¹ * x.imK]
  left_inv c := by
    have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
    have h1 : algebraMap F (New.𝔸f F) (d : F)⁻¹ * (d : New.𝔸f F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hdF, map_one]
    have h2 : algebraMap F (New.𝔸f F) ((d : F) ^ 2)⁻¹ * (d : New.𝔸f F) ^ 2 = 1 := by
      rw [← map_pow (algebraMap F (New.𝔸f F)), ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hdF), map_one]
    ext i; fin_cases i <;> simp [← mul_assoc, h1, h2]
  right_inv x := by
    have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
    have h1 : (d : New.𝔸f F) * algebraMap F (New.𝔸f F) (d : F)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hdF, map_one]
    have h2 : (d : New.𝔸f F) ^ 2 * algebraMap F (New.𝔸f F) ((d : F) ^ 2)⁻¹ = 1 := by
      rw [← map_pow (algebraMap F (New.𝔸f F)), ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hdF), map_one]
    ext <;> simp [← mul_assoc, h1, h2]
  map_add' c₁ c₂ := by ext <;> simp <;> ring
  map_smul' r c := by ext <;> simp <;> ring

lemma continuous_quatScaleEquiv (D : QuatAlg F) (d : 𝓞 F) (hd : d ≠ 0) :
    Continuous (quatScaleEquiv D d hd) :=
  continuous_iff_quat.mpr ⟨continuous_apply 0,
    continuous_const.mul (continuous_apply 1), continuous_const.mul (continuous_apply 2),
    continuous_const.mul (continuous_apply 3)⟩

def quatBoxSet (D : QuatAlg F) (d : 𝓞 F) (hd : d ≠ 0) : Set D.AdelicRing :=
  quatScaleEquiv D d hd '' ((New.intVectors (New.Ô F) (Fin 4)).toAddSubgroup : Set (Fin 4 → New.𝔸f F))

lemma isCompact_quatBoxSet (D : QuatAlg F) (d : 𝓞 F) (hd : d ≠ 0) :
    IsCompact (quatBoxSet D d hd) := by
  rw [show quatBoxSet D d hd = quatScaleEquiv D d hd '' (Set.univ.pi fun _ ↦ (New.Ô F : Set (New.𝔸f F))) by
    ext; simp [quatBoxSet, New.intVectors]]
  exact (isCompact_univ_pi fun _ ↦ New.isCompact_Ô).image (continuous_quatScaleEquiv D d hd)

lemma star_mem_quatBoxSet (D : QuatAlg F) (d : 𝓞 F) (hd : d ≠ 0)
    {x : D.AdelicRing} (hx : x ∈ quatBoxSet D d hd) : star x ∈ quatBoxSet D d hd := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨![c 0, -c 1, -c 2, -c 3], fun i ↦ ?_, by ext <;> simp [quatScaleEquiv]⟩
  fin_cases i <;> [exact hc 0; exact neg_mem (hc 1); exact neg_mem (hc 2); exact neg_mem (hc 3)]

lemma nrd_mem_Ô_of_mem_quatBoxSet (D : QuatAlg F) (d da' db' : 𝓞 F) (hd : d ≠ 0)
    (hda' : (d : F) * D.a = da') (hdb' : (d : F) * D.b = db')
    {x : D.AdelicRing} (hx : x ∈ quatBoxSet D d hd) : quatNrd x ∈ New.Ô F := by
  obtain ⟨c, hc, rfl⟩ := hx
  have ha' : algebraMap F (New.𝔸f F) D.a * (d : New.𝔸f F) = (da' : New.𝔸f F) := by
    rw [← map_mul, mul_comm, hda']
  have hb' : algebraMap F (New.𝔸f F) D.b * (d : New.𝔸f F) = (db' : New.𝔸f F) := by
    rw [← map_mul, mul_comm, hdb']
  have hnrd_eq : quatNrd (quatScaleEquiv D d hd c) = c 0 ^ 2 - (da' : New.𝔸f F) * (d : New.𝔸f F) * c 1 ^ 2 -
      (db' : New.𝔸f F) * (d : New.𝔸f F) * c 2 ^ 2 +
      (da' : New.𝔸f F) * (db' : New.𝔸f F) * (d : New.𝔸f F) ^ 2 * c 3 ^ 2 := by
    change ((quatScaleEquiv D d hd c) * star (quatScaleEquiv D d hd c)).re = _
    simp only [quatScaleEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
    linear_combination -((d : New.𝔸f F) * c 1 ^ 2) * ha' - ((d : New.𝔸f F) * c 2 ^ 2) * hb' +
      (algebraMap F (New.𝔸f F) D.b * (d : New.𝔸f F) ^ 3 * c 3 ^ 2) * ha' +
      ((da' : New.𝔸f F) * (d : New.𝔸f F) ^ 2 * c 3 ^ 2) * hb'
  rw [hnrd_eq]
  exact add_mem (sub_mem (sub_mem (pow_mem (hc 0) 2) (mul_mem (mul_mem (New.coe_mem_Ô da') (New.coe_mem_Ô d)) (pow_mem (hc 1) 2)))
    (mul_mem (mul_mem (New.coe_mem_Ô db') (New.coe_mem_Ô d)) (pow_mem (hc 2) 2)))
    (mul_mem (mul_mem (mul_mem (New.coe_mem_Ô da') (New.coe_mem_Ô db')) (pow_mem (New.coe_mem_Ô d) 2)) (pow_mem (hc 3) 2))

end Lib.HilbertGalois
