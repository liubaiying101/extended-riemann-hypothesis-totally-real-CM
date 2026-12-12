module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.Carayol.UniquePlaceBaseChangeGlue
public import Lib.HilbertGalois.Interface.WildOrdinarity
import Lib.Adelic.Hecke.ClassSums
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Local.ArtinMap
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeStep
import Lib.HilbertGalois.BaseChange.TotallyRealCyclicStep
import Lib.HilbertGalois.BaseChange.TotallyRealStepHelpers
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Solvable totally real uniformizer tower & Clifford semisimplicity descent

Two focused building blocks consumed by `UniformizerDescent` and `WildOrdinarityMain`:
1. `isSemisimpleGalRep_restrict`: Clifford's theorem in characteristic `0` (`IsSemisimpleGalRep`
   descends to `Gal(New.Ω/L)` for any finite extension `L / F` inside `New.Ω`).
2. `exists_uniformizer_killing_tower`: by strong induction on `Nat.card (localUnitChar Q.ω v).range`,
   iterates `TotallyRealCyclicStep` + `CyclicBaseChangeStep` to kill ramification of `localUnitChar Q.ω v`
   while keeping `x ∈ (localNormAt hw_v).range` and splitting `v₀ ≠ v` above `ℓ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Carayol
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UniformizerTower

private def repLin {F O' : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing O'] [IsDomain O'] (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (g : Gal(New.Ω/F)) :
    (Fin 2 → FractionRing O') ≃ₗ[FractionRing O'] (Fin 2 → FractionRing O') where
  toFun x := repMatrixK ρ g *ᵥ x; map_add' _ _ := Matrix.mulVec_add _ _ _; map_smul' c x := by simp [Matrix.mulVec_smul]
  invFun x := repMatrixK ρ g⁻¹ *ᵥ x
  left_inv x := by dsimp only; rw [Matrix.mulVec_mulVec, repMatrixK, repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  right_inv x := by dsimp only; rw [Matrix.mulVec_mulVec, repMatrixK, repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private lemma repLin_mul {F O' : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing O'] [IsDomain O'] (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (g h : Gal(New.Ω/F)) (x : Fin 2 → FractionRing O') :
    repLin ρ (g * h) x = repLin ρ g (repLin ρ h x) := by
  dsimp [repLin]; rw [Matrix.mulVec_mulVec, repMatrixK, repMatrixK, repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul]

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Clifford's theorem in characteristic `0`**: restricting a semisimple `GL₂(O')`-representation
to `Gal(New.Ω/L)` for any finite extension `L / F` inside `New.Ω` preserves `IsSemisimpleGalRep`. -/
theorem isSemisimpleGalRep_restrict {O' : Type} [CommRing O'] [IsDomain O']
    [CharZero O'] {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_ss : IsSemisimpleGalRep ρ)
    {L : Type} [Field L] [NumberField L] [Algebra F L] [Algebra L New.Ω]
    [IsScalarTower F L New.Ω] :
    IsSemisimpleGalRep
      (ρ.comp ((quadFixingSubgroup F L).subtype.comp (quadFixingEquiv F L).toMonoidHom)) := by
  classical
  let K' := FractionRing O'; let V := Fin 2 → K'
  let incl : Gal(New.Ω/L) →* Gal(New.Ω/F) := (quadFixingSubgroup F L).subtype.comp (quadFixingEquiv F L).toMonoidHom
  let H : Subgroup Gal(New.Ω/F) := quadFixingSubgroup F L
  intro W hW_L
  have hW_H : ∀ h : H, ∀ x ∈ W, repLin ρ h.1 x ∈ W := fun h x hx ↦ by
    simpa [repLin, incl, repMatrixK] using hW_L ((quadFixingEquiv F L).symm h) x hx
  by_cases hG : ∀ g : Gal(New.Ω/F), ∀ x ∈ W, repMatrixK ρ g *ᵥ x ∈ W
  · obtain ⟨W', hW', hC⟩ := hρ_ss W hG; exact ⟨W', fun g x hx ↦ hW' (incl g) x hx, hC⟩
  push Not at hG; obtain ⟨g₀, x₀, hx₀W, hx₀_not⟩ := hG
  have hfinV : Module.finrank K' V = 2 := by simp [V]
  have hfinW : Module.finrank K' W = 1 := by
    have hle : Module.finrank K' W ≤ 2 := (Submodule.finrank_le W).trans_eq hfinV
    have hne0 : Module.finrank K' W ≠ 0 := fun h0 ↦ by rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hx₀W; exact hx₀_not (hx₀W ▸ by simp [Matrix.mulVec_zero])
    have hne2 : Module.finrank K' W ≠ 2 := fun h2 ↦ hx₀_not ((Submodule.eq_top_of_finrank_eq (h2.trans hfinV.symm)) ▸ Submodule.mem_top)
    omega
  let W₀ : Submodule K' V := W.map (repLin ρ g₀).toLinearMap
  have hfinW₀ : Module.finrank K' W₀ = 1 := (LinearEquiv.finrank_map_eq _ W).trans hfinW
  have hW₀_ne : W₀ ≠ W := fun h ↦ hx₀_not (h ▸ Submodule.mem_map_of_mem hx₀W)
  have h_inf : W ⊓ W₀ = ⊥ := by
    by_contra hne
    have hpos : 0 < Module.finrank K' (W ⊓ W₀ : Submodule K' V) := Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    have hle : Module.finrank K' (W ⊓ W₀ : Submodule K' V) ≤ 1 := (Submodule.finrank_mono inf_le_left).trans_eq hfinW
    have heq1 : Module.finrank K' (W ⊓ W₀ : Submodule K' V) = 1 := by omega
    exact hW₀_ne ((Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans hfinW₀.symm)).symm.trans (Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans hfinW.symm)))
  have hcompl : IsCompl W W₀ := ⟨disjoint_iff.mpr h_inf, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W W₀; rw [h_inf, finrank_bot, add_zero, hfinW, hfinW₀] at h; exact h.trans hfinV.symm))⟩
  have hopen : H.IsOpen := by
    have hrange : incl.range = H := by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (quadFixingEquiv F L).surjective, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
    exact hrange ▸ (New.isOpenEmbedding_galois_restrict incl fun _ _ ↦ rfl).isOpen_range
  have : H.FiniteIndex := ⟨(H.quotient_finite_of_isOpen hopen).card_pos.ne'⟩
  let N : Subgroup Gal(New.Ω/F) := H.normalCore; have hN_le : N ≤ H := H.normalCore_le; have hN_norm : N.Normal := inferInstance
  have hW₀_N : ∀ n ∈ N, ∀ y ∈ W₀, repLin ρ n y ∈ W₀ := by
    rintro n hn y ⟨w, hw, rfl⟩
    refine ⟨repLin ρ (g₀⁻¹ * n * g₀) w, hW_H ⟨_, hN_le (by simpa using hN_norm.conj_mem n hn g₀⁻¹)⟩ w hw, ?_⟩
    simp only [LinearEquiv.coe_coe, ← repLin_mul]; congr 1; group
  let π : V →ₗ[K'] V := W.subtype.comp (W.projectionOnto W₀ hcompl)
  have hπ_mem (x : V) : π x ∈ W := (W.projectionOnto W₀ hcompl x).2
  have hπ_left {w : V} (hw : w ∈ W) : π w = w := congrArg Subtype.val (W.projectionOnto_apply_left hcompl ⟨w, hw⟩)
  have hπ_right {w₀ : V} (hw₀ : w₀ ∈ W₀) : π w₀ = 0 := congrArg Subtype.val (W.projectionOnto_apply_right hcompl ⟨w₀, hw₀⟩)
  have hπ_N (n : Gal(New.Ω/F)) (hn : n ∈ N) (x : V) : π (repLin ρ n x) = repLin ρ n (π x) := by
    obtain ⟨w, hw, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ W₀)
    simp only [map_add, hπ_left hw, hπ_right hw₀, add_zero, hπ_left (hW_H ⟨n, hN_le hn⟩ w hw), hπ_right (hW₀_N n hn w₀ hw₀)]
  let N' : Subgroup H := N.subgroupOf H; have : N'.Normal := hN_norm.subgroupOf H
  have hfin_HN' : Finite (H ⧸ N') := by
    refine Finite.of_injective (QuotientGroup.map N' N H.subtype fun _ h ↦ h) fun a b h ↦ ?_
    induction a using QuotientGroup.induction_on with | _ a => induction b using QuotientGroup.induction_on with | _ b =>
    exact QuotientGroup.eq.mpr ((QuotientGroup.eq (a := a.1) (b := b.1)).mp h)
  let _ : Fintype (H ⧸ N') := Fintype.ofFinite _; let m : ℕ := Nat.card (H ⧸ N')
  have hm_ne : (m : K') ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hterm_eq (h₁ h₂ : H) (hq : (h₁ : H ⧸ N') = (h₂ : H ⧸ N')) (x : V) :
      repLin ρ h₁.1 (π (repLin ρ h₁.1⁻¹ x)) = repLin ρ h₂.1 (π (repLin ρ h₂.1⁻¹ x)) := by
    rw [QuotientGroup.eq] at hq; change h₁.1⁻¹ * h₂.1 ∈ N at hq
    calc repLin ρ h₁.1 (π (repLin ρ h₁.1⁻¹ x))
        = repLin ρ h₁.1 (repLin ρ (h₁.1⁻¹ * h₂.1) (π (repLin ρ (h₁.1⁻¹ * h₂.1)⁻¹ (repLin ρ h₁.1⁻¹ x)))) := by rw [← hπ_N _ hq, ← repLin_mul, mul_inv_cancel]; simp [repLin, repMatrixK]
      _ = repLin ρ h₂.1 (π (repLin ρ h₂.1⁻¹ x)) := by rw [← repLin_mul, ← repLin_mul]; congr 2 <;> group
  let term (q : H ⧸ N') : V →ₗ[K'] V := (repLin ρ q.out.1).toLinearMap ∘ₗ π ∘ₗ (repLin ρ q.out.1⁻¹).toLinearMap
  have hterm_mk (h : H) (x : V) : term (h : H ⧸ N') x = repLin ρ h.1 (π (repLin ρ h.1⁻¹ x)) := hterm_eq _ h (QuotientGroup.out_eq' _) x
  let P : V →ₗ[K'] V := (m : K')⁻¹ • ∑ q : H ⧸ N', term q
  have hP_mem (x : V) : P x ∈ W := Submodule.smul_mem W _ (by rw [LinearMap.sum_apply]; exact Submodule.sum_mem W fun q _ ↦ hW_H q.out _ (hπ_mem _))
  have hP_left {w : V} (hw : w ∈ W) : P w = w := by
    have hq (q : H ⧸ N') : term q w = w := by
      have hqi : (q.out.1)⁻¹ = (q.out⁻¹ : H).1 := rfl; simp only [term, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hqi, hπ_left (hW_H q.out⁻¹ w hw), ← hqi, ← repLin_mul, mul_inv_cancel]; simp [repLin, repMatrixK]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hq, Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul K', smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  have hP_H (h : H) (x : V) : P (repLin ρ h.1 x) = repLin ρ h.1 (P x) := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk h)⁻¹) _ _ fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | _ k =>
    change term (k : H ⧸ N') (repLin ρ h.1 x) = repLin ρ h.1 (term (QuotientGroup.mk (h⁻¹ * k)) x)
    rw [hterm_mk, hterm_mk]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, ← repLin_mul]; congr 2; group
  refine ⟨LinearMap.ker P, fun g x hx ↦ ?_, ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun w ⟨hwW, hwP⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr ⟨P x, hP_mem x, x - P x, ?_, add_sub_cancel _ _⟩)⟩⟩
  · simp only [LinearMap.mem_ker] at hx ⊢; change P (repLin ρ (incl g) x) = 0; rw [hP_H ⟨incl g, (quadFixingEquiv F L g).2⟩ x, hx, map_zero]
  · simpa [hP_left hwW] using LinearMap.mem_ker.mp hwP
  · rw [LinearMap.mem_ker, map_sub, hP_left (hP_mem x), sub_self]

private lemma continuous_locIdele {F : Type} [Field F] [NumberField F] (v : New.FinPlace F) : Continuous (New.locIdele v) := by
  rw [Units.continuous_iff]
  have hval : (Units.val ∘ New.locIdele v) = fun x ↦ 1 + New.singleAdele v (x.val - 1) := by
    ext x w; by_cases hw : w = v; · subst hw; simp
    · simp [hw]
  have hinv : (fun x : (New.LocField v)ˣ ↦ ((New.locIdele v x)⁻¹).val) = fun x ↦ 1 + New.singleAdele v (x⁻¹.val - 1) := by
    ext x w; rw [← map_inv]; by_cases hw : w = v; · subst hw; simp
    · simp [hw]
  exact ⟨by rw [hval]; fun_prop, by rw [hinv]; fun_prop⟩

lemma locInt_unit_val_eq_one {F : Type} [Field F] [NumberField F] {v : New.FinPlace F}
    (u : (New.LocInt v)ˣ) : Valued.v (Units.map (New.LocInt v).subtype.toMonoidHom u).val = 1 := by
  have h1 : Valued.v (u.val : New.LocField v) ≤ 1 := New.mem_LocInt.mp u.val.prop
  have h2 : Valued.v ((u⁻¹).val : New.LocField v) ≤ 1 := New.mem_LocInt.mp (u⁻¹).val.prop
  have hmul : (u.val : New.LocField v) * ((u⁻¹).val : New.LocField v) = 1 := by rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
  refine le_antisymm h1 (not_lt.mp fun hlt ↦ ?_); have : Valued.v (1 : New.LocField v) < 1 := by rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt h2
  simp at this

def unitOfValOne {F : Type} [Field F] [NumberField F] {v : New.FinPlace F} (y : (New.LocField v)ˣ) (hy : Valued.v y.val = 1) : (New.LocInt v)ˣ :=
  ⟨⟨y.val, New.mem_LocInt.mpr hy.le⟩, ⟨y⁻¹.val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hy, inv_one])⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩

lemma finite_range_localUnitChar {F : Type} [Field F] [NumberField F]
    {ω : (New.𝔸f F)ˣ →* ℂˣ} (hω : IsOpen (ω.ker : Set (New.𝔸f F)ˣ)) (v : New.FinPlace F) :
    IsOpen ((localUnitChar ω v).ker : Set (New.LocInt v)ˣ) ∧ Finite (localUnitChar ω v).range := by
  refine ⟨hω.preimage ((continuous_locIdele v).comp continuous_subtypeVal.units_map), ?_⟩
  let K₀ := New.idelesUnitOff (∅ : Set (New.FinPlace F)); have : CompactSpace K₀ := isCompact_iff_compactSpace.mp New.isCompact_idelesUnitOff_empty
  let ω₀ : K₀ →* ℂˣ := ω.comp K₀.subtype; have : DiscreteTopology (K₀ ⧸ ω₀.ker) := QuotientGroup.discreteTopology (hω.preimage continuous_subtypeVal)
  have : Finite (K₀ ⧸ ω₀.ker) := finite_of_compact_of_discrete; have : Finite ω₀.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ω₀).toEquiv
  refine Finite.of_injective (fun z : (localUnitChar ω v).range ↦ (⟨z.1, by rcases z.2 with ⟨u, hu⟩; exact ⟨⟨New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u),
    New.locIdele_mem_idelesUnitOff (locInt_unit_val_eq_one u)⟩, hu⟩⟩ : ω₀.range)) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

private lemma cyclic_gen_pow_div_ne_one {C : Subgroup ℂˣ} [Finite C] {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ Nat.card C) : ∃ g : C, (∀ x : C, x ∈ Subgroup.zpowers g) ∧ g ^ (Nat.card C / p) ≠ 1 := by
  have : IsCyclic C := inferInstance; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C); refine ⟨g, hg, fun h1 ↦ ?_⟩
  have hdvd : Nat.card C ∣ Nat.card C / p := calc Nat.card C = orderOf g := (orderOf_eq_card_of_forall_mem_zpowers hg).symm
    _ ∣ Nat.card C / p := orderOf_dvd_of_pow_eq_one h1
  exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hp_dvd) hp.pos) hdvd) (Nat.div_lt_self Nat.card_pos hp.one_lt).not_ge

lemma ker_localUnitChar_le_of_pow_mem {F : Type} [Field F] [NumberField F]
    {v : New.FinPlace F} (χ : (New.LocInt v)ˣ →* ℂˣ) [Finite χ.range] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card χ.range)
    {H : Subgroup (New.LocField v)ˣ} (hH_idx : H.index = p) (hH_ram : ∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∉ H)
    (hH_pow : ∀ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∈ H → χ u ^ (Nat.card χ.range / p) = 1) :
    ∀ u : (New.LocInt v)ˣ, χ u = 1 → Units.map (New.LocInt v).subtype.toMonoidHom u ∈ H := by
  let ι_v : (New.LocInt v)ˣ →* (New.LocField v)ˣ := Units.map (New.LocInt v).subtype.toMonoidHom
  let H₀ : Subgroup (New.LocInt v)ˣ := H.comap ι_v; let ψ : (New.LocInt v)ˣ →* (New.LocField v)ˣ ⧸ H := (QuotientGroup.mk' H).comp ι_v
  have hker : ψ.ker = H₀ := by ext u; simp [ψ, H₀, QuotientGroup.eq_one_iff]
  have hH₀_dvd : H₀.index ∣ p := by rw [← hker, Subgroup.index_ker, ← hH_idx, Subgroup.index_eq_card]; exact Subgroup.card_subgroup_dvd_card ψ.range
  have hH₀_ne1 : H₀.index ≠ 1 := fun h1 ↦ by obtain ⟨u, hu⟩ := hH_ram; have htop : H₀ = ⊤ := Subgroup.index_eq_one.mp h1; exact hu (by change u ∈ H₀; rw [htop]; trivial)
  have hH₀_idx : H₀.index = p := (hp.eq_one_or_self_of_dvd _ hH₀_dvd).resolve_left hH₀_ne1
  let m : ℕ := Nat.card χ.range / p
  let K₀ : Subgroup χ.range := (MonoidHom.mk ⟨fun z : χ.range ↦ z ^ m, one_pow m⟩ fun a b ↦ mul_pow a b m).ker
  let K : Subgroup (New.LocInt v)ˣ := K₀.comap χ.rangeRestrict
  have hH₀_le_K : H₀ ≤ K := fun u hu ↦ Subtype.ext (hH_pow u hu)
  have hK_lt : K < ⊤ := by
    obtain ⟨g, -, hgm_ne⟩ := cyclic_gen_pow_div_ne_one hp hp_dvd; obtain ⟨u, hu⟩ := χ.rangeRestrict_surjective g
    rw [lt_top_iff_ne_top]; intro htop; have huK : u ∈ K := htop ▸ Subgroup.mem_top u; change (χ.rangeRestrict u) ^ m = 1 at huK; exact hgm_ne (hu ▸ huK)
  have hK_idx : K.index = p := (hp.eq_one_or_self_of_dvd _ (hH₀_idx ▸ Subgroup.index_dvd_of_le hH₀_le_K)).resolve_left (fun h1 ↦ hK_lt.ne (Subgroup.index_eq_one.mp h1))
  have hmul := Subgroup.relIndex_mul_index hH₀_le_K; rw [hK_idx, hH₀_idx] at hmul
  have hK_eq_H₀ : K = H₀ := le_antisymm (Subgroup.relIndex_eq_one.mp (mul_right_cancel₀ hp.ne_zero (hmul.trans (one_mul p).symm))) hH₀_le_K
  intro u hu; change u ∈ H₀; rw [← hK_eq_H₀]; exact Subtype.ext (by simp [hu])

lemma locIdele_localNormAt {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {v : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = v) (y : (New.LocField w)ˣ) :
    New.locIdele v (localNormAt hw y) = (New.locIdele w y).map (New.adeleNorm F L) := by rw [New.adeleNorm_locIdele]; cases hw; rfl

lemma v_localNormAt {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {v : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = v) (hwq : w.q = v.q) (y : (New.LocField w)ˣ) :
    Valued.v (localNormAt hw y).val = Valued.v y.val := by
  have hvn := New.v_localNorm (by rw [pow_one, hw, hwq] : (w.below F).q ^ 1 = w.q) y; cases hw; simpa [localNormAt] using hvn

lemma card_range_localUnitChar_lt {F L₁ : Type} [Field F] [NumberField F] [Field L₁] [NumberField L₁] [Algebra F L₁]
    {v : New.FinPlace F} {w₁ : New.FinPlace L₁} (hw₁ : w₁.below F = v) (hw₁_q : w₁.q = v.q)
    {ω : (New.𝔸f F)ˣ →* ℂˣ} {ω₁ : (New.𝔸f L₁)ˣ →* ℂˣ} (hω₁ : ω₁ = ω.comp (Units.map (New.adeleNorm F L₁)))
    [Finite (localUnitChar ω v).range] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card (localUnitChar ω v).range)
    (hH_pow : ∀ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∈ (localNormAt hw₁).range →
      localUnitChar ω v u ^ (Nat.card (localUnitChar ω v).range / p) = 1) :
    Nat.card (localUnitChar ω₁ w₁).range < Nat.card (localUnitChar ω v).range := by
  have hmap (y : (New.LocInt w₁)ˣ) : ∃ u : (New.LocInt v)ˣ,
      localNormAt hw₁ (Units.map (New.LocInt w₁).subtype.toMonoidHom y) = Units.map (New.LocInt v).subtype.toMonoidHom u ∧ localUnitChar ω₁ w₁ y = localUnitChar ω v u := by
    let yL := Units.map (New.LocInt w₁).subtype.toMonoidHom y
    let u := unitOfValOne (localNormAt hw₁ yL) ((v_localNormAt hw₁ hw₁_q yL).trans (locInt_unit_val_eq_one y))
    refine ⟨u, Units.ext rfl, ?_⟩; change ω₁ (New.locIdele w₁ yL) = ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u))
    rw [show Units.map (New.LocInt v).subtype.toMonoidHom u = localNormAt hw₁ yL from Units.ext rfl, hω₁, MonoidHom.comp_apply, locIdele_localNormAt hw₁ yL]
  have hle : (localUnitChar ω₁ w₁).range ≤ (localUnitChar ω v).range := by rintro _ ⟨y, rfl⟩; obtain ⟨u, _, hu⟩ := hmap y; exact ⟨u, hu.symm⟩
  have hlt : (localUnitChar ω₁ w₁).range < (localUnitChar ω v).range := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_; obtain ⟨g, -, hgm_ne⟩ := cyclic_gen_pow_div_ne_one hp hp_dvd
    obtain ⟨y, hy⟩ := (by rw [heq]; exact g.2 : g.1 ∈ (localUnitChar ω₁ w₁).range); obtain ⟨u, hu_norm, hu_eq⟩ := hmap y
    exact hgm_ne (Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one, ← hy, hu_eq]; exact hH_pow u ⟨Units.map (New.LocInt w₁).subtype.toMonoidHom y, hu_norm⟩))
  have : Finite (localUnitChar ω₁ w₁).range := Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  let _ : Fintype (localUnitChar ω v).range := Fintype.ofFinite _; let _ : Fintype (localUnitChar ω₁ w₁).range := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hlt
  exact Fintype.card_lt_of_injective_of_notMem (Subgroup.inclusion hlt.le) (Subgroup.inclusion_injective hlt.le) (b := ⟨x, hx1⟩)
    fun ⟨a, ha⟩ ↦ hx2 (by have h := congrArg Subtype.val ha; change a.1 = x at h; rw [← h]; exact a.2)

private lemma localNormAt_comp {F L₁ L : Type} [Field F] [NumberField F] [Field L₁] [NumberField L₁] [Field L] [NumberField L]
    [Algebra F L₁] [Algebra L₁ L] [Algebra F L] [IsScalarTower F L₁ L] {v : New.FinPlace F} {w₁ : New.FinPlace L₁} {w : New.FinPlace L}
    (hw₁ : w₁.below F = v) (hw : w.below L₁ = w₁) (hwF : w.below F = v) (y : (New.LocField w)ˣ) : localNormAt hwF y = localNormAt hw₁ (localNormAt hw y) := by
  have hadele : ∀ z : New.𝔸f L, New.adeleNorm F L z = New.adeleNorm F L₁ (New.adeleNorm L₁ L z) := New.denseRange_algebraMap_finAdele.eq
    (fun x : L ↦ by simp [New.adeleNorm_algebraMap, Algebra.norm_norm]) (New.continuous_adeleNorm F L) ((New.continuous_adeleNorm F L₁).comp (New.continuous_adeleNorm L₁ L))
  apply (New.ideleAt_locIdele v _).symm.trans; rw [← New.ideleAt_locIdele v (localNormAt hw₁ (localNormAt hw y))]
  congr 1; rw [locIdele_localNormAt hwF, locIdele_localNormAt hw₁, locIdele_localNormAt hw]; exact Units.ext (hadele _)

private lemma exists_uniformizer_killing_tower_aux {ℓ k : ℕ} [Fact ℓ.Prime] {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι) (hk3 : 3 ≤ k) :
    ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω], 2 ≤ Module.finrank ℚ F → Even (Module.finrank ℚ F) →
      ∀ {v v₀ : New.FinPlace F}, (ℓ : 𝓞 F) ∈ v.asIdeal → (ℓ : 𝓞 F) ∈ v₀.asIdeal → v ≠ v₀ → ∀ (Q : QuatOrdinaryData ℓ F k O' ι v) {S_bad : Finset (New.FinPlace F)}, Q.S ⊆ S_bad →
      ∀ {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}, IsAdicContinuousRep ρ → (∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
        ∀ B : New.ClosurePlace, New.IsPlaceOver B u → ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧ ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u) →
      ∀ (x : (New.LocField v)ˣ), Valued.v x.val = WithZero.exp (-1) → Nat.card (localUnitChar Q.ω v).range = n →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsTotallyReal L) (_ : Algebra F L) (_ : Algebra L New.Ω) (_ : IsScalarTower F L New.Ω)
        (w_v w₀ : New.FinPlace L) (hw_v : w_v.below F = v) (Q_L : QuatOrdinaryData ℓ L k O' ι w_v),
        2 ≤ Module.finrank ℚ L ∧ Even (Module.finrank ℚ L) ∧ w_v.q = v.q ∧ (ℓ : 𝓞 L) ∈ w_v.asIdeal ∧ (ℓ : 𝓞 L) ∈ w₀.asIdeal ∧ w_v ≠ w₀ ∧
        x ∈ (localNormAt hw_v).range ∧ localUnitChar Q_L.ω w_v = 1 ∧ Q_L.α_v = Q.α_v ∧
        (∀ u : (New.LocInt v)ˣ, localUnitChar Q.ω v u = 1 → Units.map (New.LocInt v).subtype.toMonoidHom u ∈ (localNormAt hw_v).range) ∧
        (∃ S_L : Finset (New.FinPlace L), Q_L.S ⊆ S_L ∧ ∀ w : New.FinPlace L, w ∉ S_L → w.q.Prime → (ℓ : 𝓞 L) ∉ w.asIdeal →
          w.below F ∉ S_bad ∧ Q_L.a_T w = Q.a_T (w.below F) ∧ Q_L.a_S w = Q.a_S (w.below F)) := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro F _ _ _ _ hdeg heven v v₀ hv hv₀ hvv₀ Q S_bad hS_le ρ hρ_cont hmatch x hx hn
  obtain ⟨hχ_open, hχ_fin⟩ := finite_range_localUnitChar Q.ω_open v; have hcard_pos : 0 < Nat.card (localUnitChar Q.ω v).range := Nat.card_pos
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · omega
  · have hχ1 : localUnitChar Q.ω v = 1 := MonoidHom.ext fun u ↦ by
      have hu : localUnitChar Q.ω v u ∈ (localUnitChar Q.ω v).range := ⟨u, rfl⟩
      rw [Subgroup.card_eq_one.mp hn] at hu; exact Subgroup.mem_bot.mp hu
    have hw_self : v.below F = v := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)
    have hnorm_self (y : (New.LocField v)ˣ) : localNormAt hw_self y = y := by
      rw [← New.ideleAt_locIdele v (localNormAt hw_self y), locIdele_localNormAt hw_self]
      have hid : New.adeleNorm F F = MonoidHom.id (New.𝔸f F) := DFunLike.ext _ _ fun z ↦
        New.denseRange_algebraMap_finAdele.eq (fun a : F ↦ by simp [New.adeleNorm_algebraMap]) (New.continuous_adeleNorm F F) continuous_id z
      simp [hid]
    refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, v, v₀, hw_self, Q,
      hdeg, heven, rfl, hv, hv₀, hvv₀, ⟨x, hnorm_self x⟩, hχ1, rfl, fun u _ ↦ ⟨_, hnorm_self _⟩, S_bad, hS_le, fun w hw _ _ ↦ ?_⟩
    have hwb : w.below F = w := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl); rw [hwb]; exact ⟨hw, rfl, rfl⟩
  · have hχ_ne : localUnitChar Q.ω v ≠ 1 := fun h1 ↦ by
      have hr : (localUnitChar Q.ω v).range = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨u, rfl⟩; simp [h1])
      have : Nat.card (localUnitChar Q.ω v).range = 1 := by rw [hr, Subgroup.card_bot]
      omega
    let p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega); have hp_dvd : p ∣ Nat.card (localUnitChar Q.ω v).range := hn ▸ Nat.minFac_dvd n
    obtain ⟨H, hH_open, hH_idx, hxH, hH_ram, hH_pow⟩ := exists_local_index_prime_subgroup v (localUnitChar Q.ω v) hχ_open hχ_ne x hx p hp hp_dvd
    have : NeZero (2 : ℕ) := ⟨by norm_num⟩; have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    let S' : Finset (New.FinPlace F) := S_bad ∪ (New.finite_natCast_mem 2).toFinset ∪ (New.finite_natCast_mem p).toFinset ∪ (New.finite_natCast_mem ℓ).toFinset ∪ {v₀}
    have hS_S' : Q.S ⊆ S' := hS_le.trans fun u hu ↦ by simp [S', hu]
    have hvS' : v ∈ S' := hS_S' Q.v_mem_S
    obtain ⟨L₁, _, _, _, _, _, _, _, σ, w₁, hw₁, hdeg₁, hσ_ord, hw₁_q, hw₁_uniq, hnorm_eq, hS_split⟩ :=
      exists_totallyReal_cyclic_step v x hx p hp H hH_open hH_idx hxH hH_ram S' hvS'
    let Q' : QuatOrdinaryData ℓ F k O' ι v := ⟨Q.D, Q.D_def, Q.𝒪, Q.φ, Q.localOrder_at_v, Q.K, Q.K_open, Q.K_le, S', hvS',
      fun u hu ↦ Q.maxCompact_off u (fun h ↦ hu (hS_S' h)), Q.r_v, Q.r_v_pos, Q.level_at_v, Q.ω, Q.ω_open, Q.ω_principal,
      Q.ω_unit_vals_O', Q.ω_unif_val_O', Q.f_D, Q.f_D_mem, Q.f_D_ne, Q.a_T, Q.a_S, fun u hu ↦ Q.heckeT_off u (fun h ↦ hu (hS_S' h)),
      fun u hu ↦ Q.heckeS_off u (fun h ↦ hu (hS_S' h)), fun u hu ↦ Q.a_S_eq_ω u (fun h ↦ hu (hS_S' h)), Q.α_v, Q.α_v_unit, Q.heckeU_v⟩
    have hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal → u ∈ Q'.S := by
      rintro u (h2 | hp_mem); · exact by simp [Q', S', h2]
      · exact by simp [Q', S', hp_mem]
    obtain ⟨Q₁, hQ₁_α, hQ₁_ω, hQ₁_off⟩ := exists_cyclic_baseChange_quatOrdinaryData hk3 hι Q' (fun _ h ↦ h) hρ_cont
      (fun u hu hu_pr hu_ell A hAu τ hτ ↦ (hmatch u (fun h ↦ hu (by simp [Q', S', h])) hu_pr hu_ell A hAu τ hτ).1) hp hdeg₁
      σ hσ_ord w₁ hw₁ hw₁_q hw₁_uniq x hx (hnorm_eq.symm ▸ hxH) (fun u hu huv ↦ hS_split u hu huv) hS_tame
    have hcard_lt : Nat.card (localUnitChar Q₁.ω w₁).range < n := hn ▸ card_range_localUnitChar_lt hw₁ hw₁_q hQ₁_ω hp hp_dvd fun u hu ↦ hH_pow u (hnorm_eq ▸ hu)
    obtain ⟨x₁, hx₁_eq⟩ : x ∈ (localNormAt hw₁).range := hnorm_eq.symm ▸ hxH
    obtain ⟨w₀₁, -, -, hw₀₁_b, -⟩ := (hS_split v₀ (by simp [S']) hvv₀.symm).2
    let incl₁ : Gal(New.Ω/L₁) →* Gal(New.Ω/F) := (quadFixingSubgroup F L₁).subtype.comp (quadFixingEquiv F L₁).toMonoidHom
    let ρ₁ : Gal(New.Ω/L₁) →* GL (Fin 2) O' := ρ.comp incl₁
    have hmatch₁ : ∀ u : New.FinPlace L₁, u ∉ Q₁.S → u.q.Prime → (ℓ : 𝓞 L₁) ∉ u.asIdeal →
        ∀ B : New.ClosurePlace, New.IsPlaceOver B u → ∀ τ : Gal(New.Ω/L₁), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ₁ τ : Matrix (Fin 2) (Fin 2) O')) = Q₁.a_T u ∧ ι ((ρ₁ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q₁.a_S u := by
      intro u hu hu_pr hu_ell B hBu τ hτ
      obtain ⟨hub_not, hQ₁_ab⟩ := hQ₁_off u hu; have hu_q_eq : u.q = (u.below F).q := (hu_pr.pow_eq_iff.mp ((u.below F).asIdeal.absNorm_pow_inertiaDeg u.asIdeal)).1.symm; obtain ⟨ha_eq, hs_eq⟩ := hQ₁_ab hu_q_eq
      have hB_below : New.IsPlaceOver B (u.below F) := fun y ↦ by simpa [New.FinPlace.below, ← IsScalarTower.algebraMap_apply F L₁ New.Ω] using hBu (RingOfIntegers.mapRingHom (algebraMap F L₁) y)
      have hτ_F := New.IsFrob.map (j := RingHom.id New.Ω) (φ := incl₁) (fun _ _ ↦ rfl) hτ
      rw [show ValuationSubring.comap B (RingHom.id New.Ω) = B from by ext; rfl, hu_q_eq] at hτ_F
      obtain ⟨htr, hdet⟩ := hmatch (u.below F) (fun h ↦ hub_not (by simp [Q', S', h])) (hu_q_eq ▸ hu_pr) (fun h ↦ hu_ell (by simpa [New.FinPlace.below] using h)) B hB_below (incl₁ τ) hτ_F
      exact ⟨htr.trans ha_eq.symm, hdet.trans (by rw [hu_q_eq, hs_eq])⟩
    obtain ⟨L, _, _, _, _, _, _, w_v, w₀, hw_v1, Q_L, hdegL, hevenL, hw_vq, hw_v_ell, hw₀_ell, hw_v₀, hx₁_norm, hQ_L_ω, hQ_L_α, hQ_L_ker, S_L, hS_L_le, hS_L_off⟩ :=
      ih _ hcard_lt L₁ (by rw [← Module.finrank_mul_finrank ℚ F L₁, hdeg₁]; exact le_mul_of_le_of_one_le hdeg hp.one_le)
        (by rw [← Module.finrank_mul_finrank ℚ F L₁, hdeg₁]; exact heven.mul_right p)
        (by simpa [New.FinPlace.below] using (hw₁ ▸ hv : (ℓ : 𝓞 F) ∈ (w₁.below F).asIdeal))
        (by simpa [New.FinPlace.below] using (hw₀₁_b ▸ hv₀ : (ℓ : 𝓞 F) ∈ (w₀₁.below F).asIdeal))
        (fun (h : w₁ = w₀₁) ↦ hvv₀ (hw₁.symm.trans (h ▸ hw₀₁_b))) Q₁ (fun _ h ↦ h) (ρ := ρ₁)
        (fun m ↦ (hρ_cont m).preimage (New.isOpenEmbedding_galois_restrict incl₁ fun _ _ ↦ rfl).continuous) hmatch₁
        x₁ ((v_localNormAt hw₁ hw₁_q x₁).symm.trans (hx₁_eq ▸ hx)) rfl
    let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra; have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower F L New.Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
      change algebraMap F New.Ω a = algebraMap L New.Ω (algebraMap L₁ L (algebraMap F L₁ a)); rw [← IsScalarTower.algebraMap_apply L₁ L New.Ω, ← IsScalarTower.algebraMap_apply F L₁ New.Ω]
    have hbelow_comp (w : New.FinPlace L) : w.below F = (w.below L₁).below F := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a ↦ by
      change RingOfIntegers.mapRingHom (algebraMap F L) a ∈ w.asIdeal ↔ RingOfIntegers.mapRingHom (algebraMap L₁ L) (RingOfIntegers.mapRingHom (algebraMap F L₁) a) ∈ w.asIdeal
      rw [show RingOfIntegers.mapRingHom (algebraMap F L) a = RingOfIntegers.mapRingHom (algebraMap L₁ L) (RingOfIntegers.mapRingHom (algebraMap F L₁) a) from Subtype.ext (IsScalarTower.algebraMap_apply F L₁ L a)])
    have hw_v : w_v.below F = v := (hbelow_comp w_v).trans (hw_v1.symm ▸ hw₁)
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      w_v, w₀, hw_v, Q_L, hdegL, hevenL, hw_vq.trans hw₁_q, hw_v_ell, hw₀_ell, hw_v₀, ?_, hQ_L_ω, hQ_L_α.trans hQ₁_α, ?_, S_L, hS_L_le, fun w hw hw_pr _ ↦ ?_⟩
    · obtain ⟨yL, hyL⟩ := hx₁_norm; exact ⟨yL, by rw [localNormAt_comp hw₁ hw_v1 hw_v yL, hyL, hx₁_eq]⟩
    · intro u hu; obtain ⟨y₁, hy₁⟩ := hnorm_eq.symm ▸ ker_localUnitChar_le_of_pow_mem (localUnitChar Q.ω v) hp hp_dvd hH_idx hH_ram (fun z hz ↦ hH_pow z (hnorm_eq ▸ hz)) u hu
      let u₁ := unitOfValOne y₁ ((v_localNormAt hw₁ hw₁_q y₁).symm.trans (hy₁.symm ▸ locInt_unit_val_eq_one u))
      have hu₁_ker : localUnitChar Q₁.ω w₁ u₁ = 1 := by change Q₁.ω (New.locIdele w₁ y₁) = 1; rw [hQ₁_ω, MonoidHom.comp_apply, ← locIdele_localNormAt hw₁ y₁, hy₁]; exact hu
      obtain ⟨yL, hyL⟩ := hQ_L_ker u₁ hu₁_ker; exact ⟨yL, by rw [localNormAt_comp hw₁ hw_v1 hw_v yL, hyL, show Units.map (New.LocInt w₁).subtype.toMonoidHom u₁ = y₁ from Units.ext rfl, hy₁]⟩
    · obtain ⟨hw₁_not, hQaT, hQaS⟩ := hS_L_off w hw hw_pr ‹_›; obtain ⟨hub_not, hQ₁_ab⟩ := hQ₁_off (w.below L₁) hw₁_not
      have hw1_q : (w.below L₁).q = w.q :=
        (hw_pr.pow_eq_iff.mp ((w.below L₁).asIdeal.absNorm_pow_inertiaDeg w.asIdeal)).1
      have hw1_pr : (w.below L₁).q.Prime := by rwa [hw1_q]
      have hw1_qF : (w.below L₁).q = ((w.below L₁).below F).q :=
        (hw1_pr.pow_eq_iff.mp (((w.below L₁).below F).asIdeal.absNorm_pow_inertiaDeg (w.below L₁).asIdeal)).1.symm
      obtain ⟨ha₁, hs₁⟩ := hQ₁_ab hw1_qF; rw [hbelow_comp w]; exact ⟨fun h ↦ hub_not (by simp [Q', S', h]), hQaT.trans ha₁, hQaS.trans hs₁⟩

variable [NumberField.IsTotallyReal F]

/-- **Solvable totally real uniformizer tower**: given any uniformizer `x ∈ F_vˣ`, builds a finite
totally real extension `L / F` inside `New.Ω` with `Even [L : ℚ]`, a totally ramified place `w_v`
above `v` (`w_v.q = v.q`, `x ∈ (localNormAt hw_v).range`), a distinct place `w₀ ≠ w_v` above `ℓ`,
and `Q_L : QuatOrdinaryData` with `localUnitChar Q_L.ω w_v = 1` and `Q_L.α_v = Q.α_v`, matching
`Q` at all prime-norm places outside `S_L`. -/
theorem exists_uniformizer_killing_tower
    {ℓ : ℕ} [Fact ℓ.Prime] (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) (Q : QuatOrdinaryData ℓ F k O' ι v)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hmatch : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsTotallyReal L)
      (_ : Algebra F L) (_ : Algebra L New.Ω) (_ : IsScalarTower F L New.Ω)
      (w_v w₀ : New.FinPlace L) (hw_v : w_v.below F = v) (Q_L : QuatOrdinaryData ℓ L k O' ι w_v),
      2 ≤ Module.finrank ℚ L ∧
      Even (Module.finrank ℚ L) ∧
      w_v.q = v.q ∧
      (ℓ : 𝓞 L) ∈ w_v.asIdeal ∧
      (ℓ : 𝓞 L) ∈ w₀.asIdeal ∧
      w_v ≠ w₀ ∧
      x ∈ (localNormAt hw_v).range ∧
      localUnitChar Q_L.ω w_v = 1 ∧
      Q_L.α_v = Q.α_v ∧
      (∀ u : (New.LocInt v)ˣ, localUnitChar Q.ω v u = 1 →
        Units.map (New.LocInt v).subtype.toMonoidHom u ∈ (localNormAt hw_v).range) ∧
      (∃ S_L : Finset (New.FinPlace L), Q_L.S ⊆ S_L ∧
        ∀ w : New.FinPlace L, w ∉ S_L → w.q.Prime → (ℓ : 𝓞 L) ∉ w.asIdeal →
          w.below F ∉ S_bad ∧ Q_L.a_T w = Q.a_T (w.below F) ∧ Q_L.a_S w = Q.a_S (w.below F)) :=
  exists_uniformizer_killing_tower_aux hι hk3 (Nat.card (localUnitChar Q.ω v).range) F hdeg heven
    hv hv₀ hvv₀ Q hS_le hρ_cont hmatch x hx rfl

end UniformizerTower

end Lib.HilbertGalois.BaseChange
