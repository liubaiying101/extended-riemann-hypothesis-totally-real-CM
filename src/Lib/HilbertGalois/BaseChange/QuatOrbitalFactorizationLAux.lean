module

public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalSplitMatching
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticMatching
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramSplitMatching
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrder
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux3
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Sheaves.Presheaf

/-! # Local-to-global scaffolding for twisted orbital factorization on `L` -/
@[expose] public section
noncomputable section
open DoubleCoset NumberField Lib.HilbertGalois
open Matrix (GeneralLinearGroup)
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois
namespace Lib.HilbertGalois.BaseChange
section OrbitalFactorizationLAux
variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field L]
  [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L] {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O']
  [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
private lemma factLAux_scalar_map {E E' : Type} [Field E] [Field E'] (f : E →+* E') (c : Eˣ) :
    GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 2) c) = GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom c) :=
  Units.ext <| Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
private lemma factLAux_cent_comm {G : Type*} [Group G] {t γ : G} (ht : t⁻¹ * γ * t = γ) : t * γ = γ * t := by
  (conv_lhs => rw [← ht]); group

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
private lemma factLAux_list_prod_mem {G : Type*} [Group G] (K : Subgroup G) (l : List G) (hl : ∀ x ∈ l, x ∈ K) : l.prod ∈ K := by
  induction l with | nil => exact K.one_mem | cons a t ih => exact K.mul_mem (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))

private lemma factLAux_testFn_scalar_mul {E : Type} [Field E] [NumberField E] {u : New.FinPlace E}
    (ω : (New.LocField u)ˣ →* ℂˣ) (K : Subgroup (GL (Fin 2) (New.LocField u))) (g₀ : GL (Fin 2) (New.LocField u))
    (hω : ∀ s : (New.LocField u)ˣ, GeneralLinearGroup.scalar (Fin 2) s * g₀ ∈ (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField u))) → ω s = 1)
    (z : (New.LocField u)ˣ) {k₁ k₂ g : GL (Fin 2) (New.LocField u)} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) :
    localDoubleCosetTestFn ω K g₀ (GeneralLinearGroup.scalar (Fin 2) z * k₁ * g * k₂) = (ω z : ℂ)⁻¹ * localDoubleCosetTestFn ω K g₀ g := by
  classical
  have h1 : GeneralLinearGroup.scalar (Fin 2) z * k₁ * g * k₂ = k₁ * (GeneralLinearGroup.scalar (Fin 2) z * g) * k₂ := (by rw [GeneralLinearGroup.scalar_commute z k₁]; simp only [mul_assoc]); rw [h1, localDoubleCosetTestFn_mul_mem ω K g₀ _ hk₁ hk₂]
  have hω' : ∀ s y, y ∈ (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField u))) → GeneralLinearGroup.scalar (Fin 2) s * y ∈ (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField u))) → ω s = 1 := fun s _ hy hsy ↦ hω s (testFnAux_doubleCoset_scalar_shift hy hsy)
  by_cases hex : ∃ w, (GeneralLinearGroup.scalar (Fin 2) w)⁻¹ * g ∈ (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField u)))
  · have hzw : (GeneralLinearGroup.scalar (Fin 2) (z * hex.choose))⁻¹ * (GeneralLinearGroup.scalar (Fin 2) z * g) ∈ (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField u))) := (by simp only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left] : (GeneralLinearGroup.scalar (Fin 2) (z * hex.choose))⁻¹ * (GeneralLinearGroup.scalar (Fin 2) z * g) = (GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ * g) ▸ hex.choose_spec
    rw [localDoubleCosetTestFn_eq_of_mem ω K g₀ hω' hzw, localDoubleCosetTestFn_eq_of_mem ω K g₀ hω' hex.choose_spec, map_mul, Units.val_mul, mul_inv, mul_comm]
  · have hneg : ¬∃ w, (GeneralLinearGroup.scalar (Fin 2) w)⁻¹ * (GeneralLinearGroup.scalar (Fin 2) z * g) ∈ (K : Set (GL (Fin 2) (New.LocField u))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField u))) := fun ⟨w, hw⟩ ↦ hex ⟨z⁻¹ * w, (by simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc] : (GeneralLinearGroup.scalar (Fin 2) (z⁻¹ * w))⁻¹ * g = (GeneralLinearGroup.scalar (Fin 2) w)⁻¹ * (GeneralLinearGroup.scalar (Fin 2) z * g)) ▸ hw⟩
    have h0 : localDoubleCosetTestFn ω K g₀ g = 0 := (by dsimp only [localDoubleCosetTestFn]; split_ifs; rfl); have h0' : localDoubleCosetTestFn ω K g₀ (GeneralLinearGroup.scalar (Fin 2) z * g) = 0 := (by dsimp only [localDoubleCosetTestFn]; split_ifs; rfl); rw [h0, h0', mul_zero]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
private lemma factLAux_locMap_sigma_comp_incl {u : New.FinPlace F} {w₀ w : New.FinPlace L} (τ : L ≃ₐ[F] L) (hw₀ : w₀.below F = u) (hw : w.below F = u) (hcom : New.FinPlace.comap τ.toRingHom w₀ = w) :
    (New.locMap τ.toRingHom hcom).comp (New.locMap (algebraMap F L) hw) = New.locMap (algebraMap F L) hw₀ :=
  RingHom.ext fun z ↦ (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F u).eq (fun x ↦ by simp [τ.commutes]) ((New.continuous_locMap _ hcom).comp (New.continuous_locMap _ hw)) (New.continuous_locMap _ hw₀) z

omit [NumberField.IsTotallyReal L] in
private lemma factLAux_eval_galois (Q : QuatOrdinaryData ℓ F k O' ι v) (σ : L ≃ₐ[F] L) {w₀ w : New.FinPlace L} (hcom : New.FinPlace.comap σ.toRingHom w₀ = w) (g : (baseChangeQuat Q.D L).QuatAdelic) :
    Units.map (baseChangeFinSplit Q.D (rfl : w₀.below F = w₀.below F) (Q.φ (w₀.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w₀ (galoisAdelic Q.D σ g)) =
      GeneralLinearGroup.map (New.locMap σ.toRingHom hcom) (Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g)) := by
  cases hcom; exact baseChangeFinSplit_evalAt_galoisAdelic Q.D Q.φ σ w₀ g

omit [NumberField.IsTotallyReal L] in
private lemma factLAux_eval_baseChange (Q : QuatOrdinaryData ℓ F k O' ι v) {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) (a : Q.D.QuatAdelic) :
    Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w (baseChangeAdelic Q.D L a)) =
      GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a)) := by
  cases hw; apply Units.ext; let f := New.locMap (algebraMap F L) (rfl : w.below F = w.below F); let y := (Q.D.evalAt (w.below F) a).val
  have hev : ((baseChangeQuat Q.D L).evalAt w (baseChangeAdelic Q.D L a)).val = ⟨f y.re, f y.imI, f y.imJ, f y.imK⟩ := QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F L) rfl _) (New.adeleMap_apply (algebraMap F L) rfl _) (New.adeleMap_apply (algebraMap F L) rfl _) (New.adeleMap_apply (algebraMap F L) rfl _)
  have hdec := congrArg (Q.φ (w.below F)) (quat_decomp y); simp only [map_add, map_smul, map_one] at hdec; change baseChangeFinSplit Q.D rfl (Q.φ (w.below F)) _ = (Q.φ (w.below F) y).map f; rw [hev, hdec]; dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]; ext i j; simp [f, Matrix.one_apply, apply_ite]

private lemma factLAux_reg_cent_comm {E : Type} [Field E] [NumberField E] {u : New.FinPlace E} {γ x y : GL (Fin 2) (New.LocField u)} (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) (hx : x * γ = γ * x) (hy : y * γ = γ * y) : x * y = y * x := by
  obtain ⟨c₁, r₁, hx'⟩ := (regular_centralizer_eq_span γ hreg x.val).mp (congrArg Units.val hx); obtain ⟨c₂, r₂, hy'⟩ := (regular_centralizer_eq_span γ hreg y.val).mp (congrArg Units.val hy)
  refine Units.ext ?_; simp only [Units.val_mul, hx', hy', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.one_mul, Matrix.mul_one]; rw [mul_comm c₂ c₁, mul_comm c₂ r₁, mul_comm r₂ c₁, mul_comm r₂ r₁]; abel

omit [NumberField.IsTotallyReal F] in
private lemma factLAux_mem_locMaxCompact_of_cent_unit_disc {u : New.FinPlace F} {γ t : GL (Fin 2) (New.LocField u)}
    (hγ : γ ∈ locMaxCompact u) (hdisc : Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1) (ht : t ∈ locCentralizer γ) (htr : Valued.v t.val.trace ≤ 1) (hdet : Valued.v t.val.det = 1) : t ∈ locMaxCompact u := by
  have hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det := fun h ↦ (by simp [h] at hdisc); obtain ⟨c, r, ht_eq⟩ := (regular_centralizer_eq_span γ hreg t.val).mp (congrArg Units.val (factLAux_cent_comm ht)); have hγ_m := (locMaxCompact_mem_iff γ).mp hγ
  have hγ_tr : Valued.v γ.val.trace ≤ 1 := (by rw [Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hγ_m.1 0 0) (hγ_m.1 1 1))); have hdt : t.val.det = c ^ 2 + c * r * γ.val.trace + r ^ 2 * γ.val.det := (by rw [ht_eq, Matrix.det_fin_two]; simp [Matrix.trace_fin_two, Matrix.det_fin_two]; ring)
  have hds : t.val.trace ^ 2 - 4 * t.val.det = r ^ 2 * (γ.val.trace ^ 2 - 4 * γ.val.det) := (by rw [show t.val.trace = 2 * c + r * γ.val.trace by rw [ht_eq]; simp [Matrix.trace_fin_two]; ring, hdt]; ring); have hv4 : Valued.v (4 : New.LocField u) ≤ 1 := (by rw [show (4 : New.LocField u) = 1 + 1 + 1 + 1 by norm_num]; exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le (by simp) (by simp))) (by simp))) (by simp)))
  have hr2 : Valued.v r ^ 2 ≤ 1 := (by rw [← map_pow, ← mul_one (Valued.v (r ^ 2))]; rw (occs := [1]) [← hdisc]; rw [← Valuation.map_mul, ← hds]; exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' htr 2) (by rw [Valuation.map_mul, hdet, mul_one]; exact hv4))); have hr_le : Valued.v r ≤ 1 := (pow_le_one_iff two_ne_zero).mp hr2
  have hc_le : Valued.v c ≤ 1 := by
    by_contra hc_gt; push Not at hc_gt; have hc2 : Valued.v c < Valued.v (c ^ 2) := (by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hc_gt) hc_gt); have h12 : Valued.v (c ^ 2 + c * r * γ.val.trace) = Valued.v (c ^ 2) := Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_mul, Valuation.map_mul]; exact (mul_le_of_le_one_right' hγ_tr).trans_lt ((mul_le_of_le_one_right' hr_le).trans_lt hc2))
    have hr2' : Valued.v (r ^ 2 * γ.val.det) < Valued.v (c ^ 2) := (by rw [Valuation.map_mul, map_pow, hγ_m.2, mul_one]; exact hr2.trans_lt (hc_gt.trans hc2)); rw [hdt, (Valuation.map_add_eq_of_lt_left _ (hr2'.trans_eq h12.symm)).trans h12] at hdet; exact absurd hdet (hc_gt.trans hc2).ne'
  refine (locMaxCompact_mem_iff t).mpr ⟨fun i j ↦ ?_, hdet⟩; rw [ht_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; exact (Valuation.map_add _ _ _).trans (max_le (by rw [Valuation.map_mul]; exact mul_le_one' hc_le (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])) (by rw [Valuation.map_mul]; exact mul_le_one' hr_le (hγ_m.1 i j)))

omit [NumberField.IsTotallyReal F] in
private lemma factLAux_splitCent_char {u : New.FinPlace F} {p : ℕ} (hp : 0 < p) (δ : Fin p → GL (Fin 2) (New.LocField u)) (h : Fin p → GL (Fin 2) (New.LocField u)) :
    let P := fun n ↦ ((List.ofFn δ).take n).prod
    h ∈ splitTwistedCentralizer hp δ ↔ h ⟨0, hp⟩ ∈ locCentralizer (splitNorm δ) ∧ ∀ i : Fin p, h i = (P i.1)⁻¹ * h ⟨0, hp⟩ * P i.1 := by
  intro P; have hP_succ : ∀ n (hn : n < p), P (n + 1) = P n * δ ⟨n, hn⟩ := fun n hn ↦ by dsimp only [P]; rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hn]), Option.toList_some, List.prod_append, List.prod_singleton, List.getElem_ofFn]
  have hP_all : ∀ {k} (hk : k + 1 = p), P k * δ ⟨k, Nat.lt_of_succ_le hk.le⟩ = splitNorm δ := fun {k} hk ↦ (hP_succ k (Nat.lt_of_succ_le hk.le)).symm.trans (by dsimp only [P]; rw [hk, List.take_of_length_le (by simp)]; rfl)
  constructor
  · intro hh; have hcoord : ∀ i : Fin p, (h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = δ i := fun i ↦ congrFun hh i
    have hind : ∀ n (hn : n < p), h ⟨n, hn⟩ = (P n)⁻¹ * h ⟨0, hp⟩ * P n := fun n hn ↦ by induction n with | zero => simp [P] | succ n ih => have hs := hcoord ⟨n, Nat.lt_of_succ_lt hn⟩; dsimp only at hs; rw [show (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨n + 1, hn⟩ from Fin.ext (Nat.mod_eq_of_lt hn)] at hs; rw [show h ⟨n + 1, hn⟩ = (δ ⟨n, Nat.lt_of_succ_lt hn⟩)⁻¹ * h ⟨n, Nat.lt_of_succ_lt hn⟩ * ((h ⟨n, Nat.lt_of_succ_lt hn⟩)⁻¹ * δ ⟨n, Nat.lt_of_succ_lt hn⟩ * h ⟨n + 1, hn⟩) by group, hs, ih (Nat.lt_of_succ_lt hn), hP_succ n (Nat.lt_of_succ_lt hn)]; group
    have hlast := hcoord ⟨p - 1, Nat.sub_lt hp one_pos⟩; dsimp only at hlast; rw [show (⟨(p - 1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [show p - 1 + 1 = p by omega]), hind (p - 1) (Nat.sub_lt hp one_pos)] at hlast
    have hPa := hP_all (show p - 1 + 1 = p by omega); refine ⟨?_, fun i ↦ hind i.1 i.2⟩; change (h ⟨0, hp⟩)⁻¹ * splitNorm δ * h ⟨0, hp⟩ = splitNorm δ; rw [show (h ⟨0, hp⟩)⁻¹ * splitNorm δ * h ⟨0, hp⟩ = P (p - 1) * (((P (p - 1))⁻¹ * h ⟨0, hp⟩ * P (p - 1))⁻¹ * δ ⟨p - 1, Nat.sub_lt hp one_pos⟩ * h ⟨0, hp⟩) by rw [← hPa]; group, hlast, hPa]
  · rintro ⟨hh0, hhi⟩; refine funext fun i ↦ ?_; change (h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = δ i
    by_cases hlt : i.1 + 1 < p
    · rw [hhi i, show (⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨i.1 + 1, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt), hhi ⟨i.1 + 1, hlt⟩, hP_succ i.1 i.2]; group
    · have hi1 : i.1 + 1 = p := (by omega); have hPa := hP_all hi1; rw [hhi i, show (⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ from Fin.ext (by simp [hi1])]; rw [show ((P i.1)⁻¹ * h ⟨0, hp⟩ * P i.1)⁻¹ * δ i * h ⟨0, hp⟩ = (P i.1)⁻¹ * ((h ⟨0, hp⟩)⁻¹ * (P i.1 * δ i) * h ⟨0, hp⟩) by group, hPa, hh0, ← hPa]; group

private lemma factLAux_unique_doubleCoset_of_sum_eq_one {G : Type*} [Group G] (H ZK T₀ : Subgroup G) (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hHZK : H ⊓ ZK = T₀) (Φ : DoubleCoset.Quotient (H : Set G) (ZK : Set G) → ℂ) (hΦ_val : ∀ q, Φ q = 0 ∨ Φ q = 1) (hΦ_1 : Φ (DoubleCoset.mk H ZK 1) = 1)
    (hsupp : {q | Φ q ≠ 0}.Finite) (hpos : ∀ x : G, 0 < T₀.relIndex (H ⊓ (ConjAct.toConjAct x • ZK)) ∧ 0 < (H ⊓ (ConjAct.toConjAct x • ZK)).relIndex T₀)
    (hsum : (∑ᶠ q : DoubleCoset.Quotient (H : Set G) (ZK : Set G), let S_q := H ⊓ (ConjAct.toConjAct q.out • ZK); ((T₀.relIndex S_q : ℂ)⁻¹ * (S_q.relIndex T₀ : ℂ)) * Φ q) = 1)
    {q : DoubleCoset.Quotient (H : Set G) (ZK : Set G)} (hq : Φ q = 1) : q = DoubleCoset.mk H ZK 1 := by
  classical
  let q₁ := DoubleCoset.mk H ZK (1 : G); let w_fn : DoubleCoset.Quotient (H : Set G) (ZK : Set G) → ℝ := fun r ↦ let S_r := H ⊓ (ConjAct.toConjAct r.out • ZK); ((T₀.relIndex S_r : ℝ)⁻¹ * (S_r.relIndex T₀ : ℝ)) * (if Φ r = 1 then 1 else 0)
  have hcast : ∀ r, (let S_r := H ⊓ (ConjAct.toConjAct r.out • ZK); ((T₀.relIndex S_r : ℂ)⁻¹ * (S_r.relIndex T₀ : ℂ)) * Φ r) = (w_fn r : ℂ) := fun r ↦ by rcases hΦ_val r with h | h <;> simp [w_fn, h]
  have hsmul_self : ∀ {A : Subgroup G} {a : G}, a ∈ A → ConjAct.toConjAct a • A = A := fun {A a} ha ↦ by ext y; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_inv_smul]; exact ⟨fun hy ↦ by simpa [mul_assoc] using A.mul_mem (A.mul_mem ha hy) (A.inv_mem ha), fun hy ↦ A.mul_mem (A.mul_mem (A.inv_mem ha) hy) ha⟩
  have hw1 : w_fn q₁ = 1 := by
    obtain ⟨h, hh, k, hk, hq1⟩ := DoubleCoset.mk_out_eq_mul H ZK (1 : G); have hSq : H ⊓ (ConjAct.toConjAct q₁.out • ZK) = T₀ := by
      rw [hq1, mul_one, map_mul, mul_smul, hsmul_self hk, ← hsmul_self hh, ← Subgroup.smul_inf, hHZK]; have hmemH : ∀ x ∈ T₀, x ∈ H := fun x hx ↦ (hHZK ▸ (inf_le_left : H ⊓ ZK ≤ H)) hx
      ext y; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_inv_smul]; refine ⟨fun hy ↦ ?_, fun hy ↦ by rwa [show h⁻¹ * y * h = y by rw [mul_assoc, hcomm y (hmemH y hy) h hh]; group]⟩
      have hc : (h⁻¹ * y * h) * h = h * (h⁻¹ * y * h) := hcomm _ (hmemH _ hy) _ hh; rwa [show y = (h * (h⁻¹ * y * h)) * h⁻¹ by group, ← hc, mul_assoc, mul_inv_cancel, mul_one]
    simpa [w_fn, hSq, Subgroup.relIndex_self] using hΦ_1
  let S_fin : Finset (DoubleCoset.Quotient (H : Set G) (ZK : Set G)) := insert q₁ hsupp.toFinset; have hsum_R : ∑ r ∈ S_fin, w_fn r = 1 := Complex.ofReal_injective <| (by rw [Complex.ofReal_sum, ← finsum_eq_sum_of_support_subset _ (fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr fun h0 ↦ hr (by simp [w_fn, h0]))))]; simpa [hcast] using hsum)
  have h_er : ∑ r ∈ S_fin.erase q₁, w_fn r = 0 := (by have := Finset.add_sum_erase S_fin w_fn (Finset.mem_insert_self q₁ _); rw [hw1, hsum_R] at this; linarith); have h_all := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ by change 0 ≤ ((T₀.relIndex _ : ℝ)⁻¹ * _) * (if Φ r = 1 then 1 else 0); positivity)).mp h_er
  by_contra hne; obtain ⟨hp1, hp2⟩ := hpos q.out; have hwq : 0 < w_fn q := (by dsimp only [w_fn]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn), mul_one]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hp1)) (Nat.cast_pos.mpr hp2)); exact hwq.ne' (h_all q (Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr (show Φ q ≠ 0 from hq ▸ one_ne_zero))⟩))

/-- **L-side local test-function invariance & transport** (nonsplit and split places). -/
theorem factLAux_testFn_props (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p)
    (hS_split : ∀ u ∈ Q.S, u ≠ v → (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (S : TwistedTraceSetup Q p σ w_v hw_v x) (g_L : ∀ w, GL (Fin 2) (New.LocField w))
    (hscal : ∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ),
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      GeneralLinearGroup.scalar (Fin 2) z * g_L w ∈ Kw * {g_L w} * Kw →
        GeneralLinearGroup.scalar (Fin 2) z ∈ S.K_L_loc w) :
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    (∀ (w : New.FinPlace L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (g k),
      k ∈ locCenter w ⊔ S.K_L_loc w →
      localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w) (g_L w)
        (k⁻¹ * g * GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) k) =
      localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w) (g_L w) g) ∧
    (∀ u, (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) → ∀ w₀,
      let w_of : Fin p → New.FinPlace L := fun i ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w₀
      ∀ (hw_i : ∀ i, (w_of i).below F = u) (e : ∀ i, New.LocField u ≃+* New.LocField (w_of i)),
        (∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) →
        let ω_u := Q.ω.comp (New.locIdele u); let K_u := S.K'_F_loc u
        let mL (i : Fin p) := GeneralLinearGroup.map (e i).symm.toRingHom
        (∀ i g, g ∈ K_u ↔ GeneralLinearGroup.map (e i).toRingHom g ∈ S.K_L_loc (w_of i)) ∧
        (∀ i g, localDoubleCosetTestFn (ω_L.comp (New.locIdele (w_of i))) (S.K_L_loc (w_of i))
          (g_L (w_of i)) g = localDoubleCosetTestFn ω_u K_u (mL i (g_L (w_of i))) (mL i g)) ∧
        (∀ g k, k ∈ Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ
          (fun _ : Fin p ↦ K_u) → (∏ i, localDoubleCosetTestFn ω_u K_u (mL i (g_L (w_of i)))
            ((k⁻¹ * g * splitShift hp.pos k) i)) =
          ∏ i, localDoubleCosetTestFn ω_u K_u (mL i (g_L (w_of i))) (g i))) := by
  classical
  intro ω_L; have hω_L_scal : ∀ (w : New.FinPlace L) (s : (New.LocField w)ˣ), GeneralLinearGroup.scalar (Fin 2) s * g_L w ∈ (S.K_L_loc w : Set (GL (Fin 2) (New.LocField w))) * {g_L w} * (S.K_L_loc w : Set (GL (Fin 2) (New.LocField w))) → (ω_L.comp (New.locIdele w)) s = 1 := fun w s hs ↦ by
    have hmem : quatLocEmb (baseChangeQuat Q.D L) w (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) (GeneralLinearGroup.scalar (Fin 2) s) ∈ S.K_L := ((mem_K_L_iff_and_isLocalLevelAt S).2 w).1 _ (hscal w s hs); rw [quatLocEmb_scalar] at hmem; exact omega_L_triv_on_K_L S hp hdeg hσ_ord hS_split (New.locIdele w s) hmem
  refine ⟨fun w hw_fix g k hk ↦ ?_, fun u hsplit w₀ hw_i e he ↦ ?_⟩
  · obtain ⟨c, k₀, hk₀, rfl⟩ := mem_locCenter_sup_iff.mp hk; let σ_loc := New.locMap σ.toRingHom hw_fix
    have hk₁ : GeneralLinearGroup.map σ_loc k₀ ∈ S.K_L_loc w := (by have h2 := ((mem_K_L_iff_and_isLocalLevelAt S).1 _).mp (S.K_L_gal _ (((mem_K_L_iff_and_isLocalLevelAt S).2 w).1 k₀ hk₀)) w; change Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w (galoisAdelic Q.D σ (quatLocEmb (baseChangeQuat Q.D L) w (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) k₀))) ∈ S.K_L_loc w at h2; rwa [factLAux_eval_galois Q σ hw_fix, evalAt_quatLocEmb] at h2)
    have hmul : (GeneralLinearGroup.scalar (Fin 2) c * k₀)⁻¹ * g * GeneralLinearGroup.map σ_loc (GeneralLinearGroup.scalar (Fin 2) c * k₀) = GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * Units.map σ_loc.toMonoidHom c) * k₀⁻¹ * g * GeneralLinearGroup.map σ_loc k₀ := (by rw [map_mul, factLAux_scalar_map, mul_inv_rev, ← map_inv (GeneralLinearGroup.scalar (Fin 2)) c]; simp only [mul_assoc]; rw [← mul_assoc g, ← GeneralLinearGroup.scalar_commute _ g, mul_assoc _ g, ← mul_assoc (GeneralLinearGroup.scalar (Fin 2) c⁻¹), ← map_mul, ← mul_assoc k₀⁻¹, ← GeneralLinearGroup.scalar_commute _ k₀⁻¹, mul_assoc _ k₀⁻¹, ← mul_assoc _ g])
    have hω_eq : (ω_L.comp (New.locIdele w)) (c⁻¹ * Units.map σ_loc.toMonoidHom c) = 1 := (by simp only [ω_L, MonoidHom.comp_apply, map_mul, map_inv, charTrivAux_adeleNorm_locIdele_at (rfl : w.below F = w.below F)]; rw [localNormAt_sigma_eq (rfl : w.below F = w.below F) hp hdeg σ hσ_ord hw_fix (t := c) (t' := Units.map σ_loc.toMonoidHom c) rfl, inv_mul_cancel]); rw [hmul, factLAux_testFn_scalar_mul _ _ _ (hω_L_scal w) _ (inv_mem hk₀) hk₁, hω_eq]; simp
  · intro ω_u K_u mL; have hu_v : u ≠ v := fun h ↦ let ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsplit; hne ((hw_v_uniq w₁ (h ▸ hw₁)).trans (hw_v_uniq w₂ (h ▸ hw₂)).symm); have hu_R : u ∉ S.Ram_aux := fun h ↦ let ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsplit; hne (((S.Ram_aux_props u h).2.2.2.2.2.1 w₁ hw₁).trans ((S.Ram_aux_props u h).2.2.2.2.2.1 w₂ hw₂).symm)
    have hK_iff : ∀ i g, g ∈ K_u ↔ GeneralLinearGroup.map (e i).toRingHom g ∈ S.K_L_loc ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) := fun i g ↦ by
      rw [show GeneralLinearGroup.map (e i).toRingHom g = GeneralLinearGroup.map (New.locMap (algebraMap F L) (hw_i i)) g from Units.ext (Matrix.ext fun r c ↦ he i (g.val r c))]
      by_cases huS : u ∈ Q.S; · exact (S.K'_F_loc_le_K_L_split u huS hu_v _ (hw_i i)).2 g
      · obtain ⟨hKu, hLw, _⟩ := S.unram_off_SL u huS hu_R; dsimp only [K_u]; rw [hKu, (hLw _ (hw_i i)).2, locMaxCompact_mem_iff, locMaxCompact_mem_iff]; simp only [GeneralLinearGroup.map_apply, Matrix.det_fin_two, ← map_mul, ← map_sub, charTrivAux_v_locMap_eq_of_ramificationIdx_eq_one (hw_i i) (charTrivAux_split_ram_inertia_eq_one hp hdeg hsplit (hw_i i)).2.1]
    have hω_eq : ∀ i (z : (New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))ˣ), (ω_L.comp (New.locIdele _)) z = ω_u (Units.map (e i).symm.toMonoidHom z) := fun i z ↦ by
      let z₀ := Units.map (e i).symm.toMonoidHom z; have ⟨_, hram, hin⟩ := charTrivAux_split_ram_inertia_eq_one hp hdeg hsplit (hw_i i); have hn := charTrivAux_localNormAt_locMap_self (hw_i i) 1 1 hram hin z₀
      rw [one_mul, pow_one, ← show z = Units.map (New.locMap (algebraMap F L) (hw_i i)).toMonoidHom z₀ from Units.ext (by change z.val = New.locMap (algebraMap F L) (hw_i i) ((e i).symm z.val); rw [← he i, (e i).apply_symm_apply])] at hn; simp only [ω_L, ω_u, MonoidHom.comp_apply]; rw [charTrivAux_adeleNorm_locIdele_at (hw_i i), hn]
    have hmL_inv : ∀ i g, GeneralLinearGroup.map (e i).toRingHom (mL i g) = g := fun i g ↦ Units.ext (Matrix.ext fun r c ↦ (e i).apply_symm_apply (g.val r c))
    have hω_Ku : ∀ i (s : (New.LocField u)ˣ), GeneralLinearGroup.scalar (Fin 2) s * mL i (g_L _) ∈ (K_u : Set (GL (Fin 2) (New.LocField u))) * {mL i (g_L _)} * (K_u : Set (GL (Fin 2) (New.LocField u))) → ω_u s = 1 := fun i s hs ↦ by
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hs; have h1 := congrArg (GeneralLinearGroup.map (e i).toRingHom) heq; simp only [map_mul, hmL_inv, factLAux_scalar_map] at h1
      have h2 := hω_L_scal _ (Units.map (e i).toMonoidHom s) (testFnAux_mem_doubleCoset.mpr ⟨_, (hK_iff i k₁).mp hk₁, _, (hK_iff i k₂).mp hk₂, h1⟩); rwa [hω_eq i, show Units.map (e i).symm.toMonoidHom (Units.map (e i).toMonoidHom s) = s from Units.ext ((e i).symm_apply_apply s.val)] at h2
    refine ⟨hK_iff, fun i g ↦ ?_, fun g k hk ↦ ?_⟩
    · let wi := (New.FinPlace.comap σ.toRingHom)^[i.1] w₀
      have hmem_iff : ∀ z : (New.LocField wi)ˣ, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈ (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) * {g_L wi} * (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) ↔ (GeneralLinearGroup.scalar (Fin 2) (Units.map (e i).symm.toMonoidHom z))⁻¹ * mL i g ∈ (K_u : Set (GL (Fin 2) (New.LocField u))) * {mL i (g_L wi)} * (K_u : Set (GL (Fin 2) (New.LocField u))) := fun z ↦ by
        simp only [testFnAux_mem_doubleCoset]; exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨mL i a, (hK_iff i _).mpr (by rwa [hmL_inv]), mL i b, (hK_iff i _).mpr (by rwa [hmL_inv]), by simpa only [mL, map_mul, map_inv, factLAux_scalar_map] using congrArg (mL i) hab⟩, fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨_, (hK_iff i a).mp ha, _, (hK_iff i b).mp hb, by simpa only [map_mul, map_inv, hmL_inv, factLAux_scalar_map, show Units.map (e i).toMonoidHom (Units.map (e i).symm.toMonoidHom z) = z from Units.ext ((e i).apply_symm_apply z.val)] using congrArg (GeneralLinearGroup.map (e i).toRingHom) hab⟩⟩
      have hwell_L : ∀ s (y : GL (Fin 2) (New.LocField wi)), y ∈ (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) * {g_L wi} * (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) → GeneralLinearGroup.scalar (Fin 2) s * y ∈ (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) * {g_L wi} * (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) → (ω_L.comp (New.locIdele wi)) s = 1 := fun s _ hy hsy ↦ hω_L_scal wi s (testFnAux_doubleCoset_scalar_shift hy hsy)
      have hwell_u : ∀ s (y : GL (Fin 2) (New.LocField u)), y ∈ (K_u : Set (GL (Fin 2) (New.LocField u))) * {mL i (g_L wi)} * (K_u : Set (GL (Fin 2) (New.LocField u))) → GeneralLinearGroup.scalar (Fin 2) s * y ∈ (K_u : Set (GL (Fin 2) (New.LocField u))) * {mL i (g_L wi)} * (K_u : Set (GL (Fin 2) (New.LocField u))) → ω_u s = 1 := fun s _ hy hsy ↦ hω_Ku i s (testFnAux_doubleCoset_scalar_shift hy hsy)
      by_cases hex : ∃ z, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈ (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi))) * {g_L wi} * (S.K_L_loc wi : Set (GL (Fin 2) (New.LocField wi)))
      · rw [localDoubleCosetTestFn_eq_of_mem _ _ _ hwell_L hex.choose_spec, localDoubleCosetTestFn_eq_of_mem _ _ _ hwell_u ((hmem_iff hex.choose).mp hex.choose_spec), hω_eq i]
      · have hneg : ¬∃ z', (GeneralLinearGroup.scalar (Fin 2) z')⁻¹ * mL i g ∈ (K_u : Set (GL (Fin 2) (New.LocField u))) * {mL i (g_L wi)} * (K_u : Set (GL (Fin 2) (New.LocField u))) := fun ⟨z', hz'⟩ ↦ hex ⟨Units.map (e i).toMonoidHom z', (hmem_iff _).mpr <| by rwa [show Units.map (e i).symm.toMonoidHom (Units.map (e i).toMonoidHom z') = z' from Units.ext ((e i).symm_apply_apply z'.val)]⟩
        have h0 : localDoubleCosetTestFn (ω_L.comp (New.locIdele wi)) (S.K_L_loc wi) (g_L wi) g = 0 := (by dsimp only [localDoubleCosetTestFn]; split_ifs with h; exact absurd h hex; rfl); have h0' : localDoubleCosetTestFn ω_u K_u (mL i (g_L wi)) (mL i g) = 0 := (by dsimp only [localDoubleCosetTestFn]; split_ifs with h; exact absurd h hneg; rfl); rw [h0, h0']
    · have hk_pi : k ∈ Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u ⊔ K_u) := (sup_le (fun _ hf _ hi ↦ Subgroup.mem_sup_left (hf _ hi)) (fun _ hf _ hi ↦ Subgroup.mem_sup_right (hf _ hi)) : Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ K_u) ≤ _) hk
      choose z k' hk' hk_eq using fun i ↦ mem_locCenter_sup_iff.mp (hk_pi i (Set.mem_univ i)); let next : Fin p → Fin p := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩
      have hcoord : ∀ i : Fin p, (k⁻¹ * g * splitShift hp.pos k) i = GeneralLinearGroup.scalar (Fin 2) ((z i)⁻¹ * z (next i)) * (k' i)⁻¹ * g i * k' (next i) := fun i ↦ by change (k i)⁻¹ * g i * k (next i) = _; rw [hk_eq i, hk_eq (next i), mul_inv_rev, ← map_inv]; simp only [mul_assoc]; rw [← mul_assoc (g i), ← GeneralLinearGroup.scalar_commute _ (g i), mul_assoc _ (g i), ← mul_assoc (GeneralLinearGroup.scalar (Fin 2) (z i)⁻¹), ← map_mul, ← mul_assoc (k' i)⁻¹, ← GeneralLinearGroup.scalar_commute _ (k' i)⁻¹, mul_assoc _ (k' i)⁻¹, ← mul_assoc _ (g i)]
      simp_rw [fun i ↦ hcoord i ▸ factLAux_testFn_scalar_mul ω_u K_u (mL i (g_L _)) (hω_Ku i) _ (K_u.inv_mem (hk' i)) (hk' (next i)), Finset.prod_mul_distrib]
      have hnext_bij : Function.Bijective next := Function.bijective_iff_has_inverse.mpr ⟨fun i ↦ ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩, fun i ↦ Fin.ext (by have hi := i.2; have hp1 := hp.pos; simp only [next]; rw [Nat.mod_add_mod, show i.1 + 1 + (p - 1) = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]), fun i ↦ Fin.ext (by have hi := i.2; have hp1 := hp.pos; simp only [next]; rw [Nat.mod_add_mod, show i.1 + (p - 1) + 1 = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])⟩
      have hunit_prod : (∏ i : Fin p, ((z i)⁻¹ * z (next i))) = 1 := (by rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Fintype.prod_bijective next hnext_bij _ _ (fun _ ↦ rfl), inv_mul_cancel]); rw [Finset.prod_inv_distrib, show (∏ i : Fin p, (ω_u ((z i)⁻¹ * z (next i)) : ℂ)) = (Units.coeHom ℂ) (ω_u (∏ i : Fin p, ((z i)⁻¹ * z (next i)))) by rw [map_prod, map_prod]; rfl, hunit_prod, map_one, map_one, inv_one, one_mul]

/-- **Placewise centralizer, reference-subgroup, and Galois-action matching on `L`**. -/
theorem factLAux_placewise_centralizer_and_ref (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p) (γ : Q.D.Carrierˣ)
    (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) (δ : (baseChangeQuat Q.D L).Carrierˣ)
    (hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    let D_L := baseChangeQuat Q.D L
    let pF u g := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g)
    let pL (w : New.FinPlace L) g := Units.map (baseChangeFinSplit Q.D
      (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom (D_L.evalAt w g)
    (∀ u (w : New.FinPlace L) (hw : w.below F = u) a, pL w (baseChangeAdelic Q.D L a) =
      GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (pF u a)) ∧
    (∀ u (w : New.FinPlace L) (hw : w.below F = u) (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      let σ_loc := New.locMap σ.toRingHom hw_fix
      let ι_GL := GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
      let γ_u := pF u (Q.D.diagEmb γ); let δ_w := pL w (D_L.diagEmb δ)
      (∀ g, pL w (galoisAdelic Q.D σ g) = GeneralLinearGroup.map σ_loc (pL w g)) ∧
      IsLocalNormAt hw σ_loc p δ_w γ_u ∧ locTwistedCentralizer σ_loc δ_w = (locCentralizer γ_u).map
        ι_GL ∧ locTwistedCompactModCenter σ_loc δ_w = (locCompactModCenter γ_u).map ι_GL) ∧
    (∀ u w₀, let w_of : Fin p → New.FinPlace L := fun i ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w₀
      ∀ (hw_i : ∀ i, (w_of i).below F = u) (e : ∀ i, New.LocField u ≃+* New.LocField (w_of i)),
        (∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) →
        let mL (i : Fin p) := GeneralLinearGroup.map (e i).symm.toRingHom
        let γ_u := pF u (Q.D.diagEmb γ); let δ_u := fun i ↦ mL i (pL (w_of i) (D_L.diagEmb δ))
        let diag := MonoidHom.pi (fun _ : Fin p ↦ MonoidHom.id (GL (Fin 2) (New.LocField u)))
        (∀ g i, mL i (pL (w_of i) (galoisAdelic Q.D σ g)) =
          splitShift hp.pos (fun j ↦ mL j (pL (w_of j) g)) i) ∧ splitNorm δ_u = γ_u ∧
        splitTwistedCentralizer hp.pos δ_u = (locCentralizer γ_u).map diag ∧
        splitTwistedCompactModCenter hp.pos δ_u = (locCompactModCenter γ_u).map diag) := by
  have _ := ‹NumberField.IsTotallyReal L›; intro D_L pF pL
  have hpL_one : ∀ w, pL w 1 = 1 := fun w ↦ (by dsimp only [pL]; simp); have hpL_mul : ∀ w a b, pL w (a * b) = pL w a * pL w b := fun w a b ↦ (by dsimp only [pL]; simp)
  have hbc : ∀ u (w : New.FinPlace L) (hw : w.below F = u) a, pL w (baseChangeAdelic Q.D L a) = GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (pF u a) := fun u w hw a ↦ factLAux_eval_baseChange Q hw a; have hcent := centralizer_adelic_comm_and_baseChange_iso Q.D Q.D_def hp hdeg σ hσ_ord γ hreg δ hnorm
  have hreg_u : ∀ u, (pF u (Q.D.diagEmb γ)).val.trace ^ 2 ≠ 4 * (pF u (Q.D.diagEmb γ)).val.det := fun u h ↦ by
    have htd := volumeAux_trace_det_quatMap (Q.φ u) γ.val; have hev : (Q.D.evalAt u (Q.D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val := QuaternionAlgebra.ext rfl rfl rfl rfl; change (Q.φ u (Q.D.evalAt u (Q.D.diagEmb γ)).val).trace ^ 2 = 4 * (Q.φ u (Q.D.evalAt u (Q.D.diagEmb γ)).val).det at h; rw [hev, htd.1, htd.2] at h; exact hreg ((algebraMap F (New.LocField u)).injective (by simpa [map_pow, map_mul, map_ofNat] using h))
  let γ_L : D_L.Carrierˣ := Units.map (quatMap (algebraMap F L)).toMonoidHom γ; have hgal_diag : ∀ x : D_L.Carrierˣ, galoisAdelic Q.D σ (D_L.diagEmb x) = D_L.diagEmb (galoisCarrier Q.D σ x) := fun _ ↦ Units.ext (QuaternionAlgebra.ext (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _))
  have hgalC_pow : ∀ (n : ℕ) (y : D_L.Carrierˣ), ((galoisCarrier Q.D σ)^[n]) y = galoisCarrier Q.D (σ ^ n) y := fun n ↦ by induction n with | zero => intro _; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl) | succ n ih => intro y; rw [Function.iterate_succ_apply', ih, pow_succ']; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
  have hδ_comm_γ : δ * γ_L = γ_L * δ := by
    have hgalC_base : galoisCarrier Q.D σ γ_L = γ_L := Units.ext (QuaternionAlgebra.ext (σ.commutes _) (σ.commutes _) (σ.commutes _) (σ.commutes _)); have hmap : ∀ n x, galoisCarrier Q.D σ (globalTwistedNorm Q.D σ n x) = x⁻¹ * globalTwistedNorm Q.D σ n x * ((galoisCarrier Q.D σ)^[n]) x := fun n ↦ by induction n with | zero => intro x; rw [globalTwistedNorm.eq_def]; simp | succ n ih => intro x; (conv_lhs => rw [globalTwistedNorm.eq_def]); (conv_rhs => rw [globalTwistedNorm.eq_def]); rw [map_mul, ih, map_mul, map_mul, map_inv, Function.iterate_succ_apply']; group
    have hm := hmap p δ; rw [show globalTwistedNorm Q.D σ p δ = γ_L from hnorm, hgalC_base, hgalC_pow, (by rw [← hσ_ord, pow_orderOf_eq_one] : σ ^ p = 1), show galoisCarrier Q.D (1 : L ≃ₐ[F] L) δ = δ from Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)] at hm; exact factLAux_cent_comm hm.symm
  have hbc_diag : baseChangeAdelic Q.D L (Q.D.diagEmb γ) = D_L.diagEmb γ_L := Units.ext (QuaternionAlgebra.ext (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _))
  refine ⟨hbc, fun u w hw hw_fix ↦ ?_, fun u w₀ hw_i e he ↦ ?_⟩
  · intro σ_loc ι_GL γ_u δ_w; have hgal_w : ∀ g, pL w (galoisAdelic Q.D σ g) = GeneralLinearGroup.map σ_loc (pL w g) := fun g ↦ factLAux_eval_galois Q σ hw_fix g
    have hstep : ∀ n : ℕ, locTwistedNorm σ_loc n δ_w = pL w (D_L.diagEmb (globalTwistedNorm Q.D σ n δ)) := fun n ↦ by induction n with | zero => rw [locTwistedNorm, globalTwistedNorm.eq_def, map_one, hpL_one] | succ n ih => rw [locTwistedNorm, globalTwistedNorm.eq_def]; dsimp only; rw [map_mul, hpL_mul, ih, ← hgal_w, ← hpL_mul, hgal_diag, hpL_mul]
    have hnorm_w : IsLocalNormAt hw σ_loc p δ_w γ_u := ⟨1, by rw [inv_one, one_mul, mul_one, hstep p, hnorm, ← hbc_diag, hbc u w hw]⟩; have hι_reg : (ι_GL γ_u).val.trace ^ 2 ≠ 4 * (ι_GL γ_u).val.det := fun h ↦ hreg_u u <| (New.locMap (algebraMap F L) hw).injective (by simpa [ι_GL, Matrix.trace_fin_two, Matrix.det_fin_two, map_ofNat] using h)
    have hδγ_w : δ_w * ι_GL γ_u = ι_GL γ_u * δ_w := (by rw [← hbc u w hw, hbc_diag]; change pL w (D_L.diagEmb δ) * pL w (D_L.diagEmb γ_L) = _; rw [← hpL_mul, ← hpL_mul, ← map_mul, ← map_mul, hδ_comm_γ])
    have hcent_eq : locTwistedCentralizer σ_loc δ_w = (locCentralizer γ_u).map ι_GL := by
      refine le_antisymm ?_ ?_
      · intro t ht; let t_ad := quatLocEmb D_L w (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) t
        have ht_ad_mem : t_ad ∈ quatTwistedCentAdelic D_L (galoisAdelic Q.D σ).toMonoidHom δ := by
          have hev : ∀ w' : New.FinPlace L, D_L.evalAt w' (t_ad⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ t_ad) = D_L.evalAt w' (D_L.diagEmb δ) := fun w' ↦ by
            apply Units.map_injective (f := (baseChangeFinSplit Q.D (rfl : w'.below F = w'.below F) (Q.φ (w'.below F))).toMulEquiv.toMonoidHom) (baseChangeFinSplit Q.D (rfl : w'.below F = w'.below F) (Q.φ (w'.below F))).injective; change pL w' (t_ad⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ t_ad) = pL w' (D_L.diagEmb δ); rw [hpL_mul, hpL_mul, show pL w' t_ad⁻¹ = (pL w' t_ad)⁻¹ by dsimp only [pL]; simp]
            by_cases hw' : w' = w
            · subst hw'; rw [hgal_w t_ad]; change (pL w' t_ad)⁻¹ * δ_w * GeneralLinearGroup.map σ_loc (pL w' t_ad) = δ_w; rw [show pL w' t_ad = t from evalAt_quatLocEmb (D := D_L) t]; exact ht
            · have hcom_ne : w'.comap σ.toRingHom ≠ w := fun heq ↦ hw' <| by ext y; have hy := iff_of_eq (congrArg (fun q : New.FinPlace L ↦ RingOfIntegers.mapRingHom σ.symm.toRingHom y ∈ q.asIdeal) (heq.trans hw_fix.symm)); rw [New.FinPlace.mem_comap, New.FinPlace.mem_comap] at hy; rwa [show RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom σ.symm.toRingHom y) = y from Subtype.ext (σ.apply_symm_apply y.1)] at hy
              have h1 : ∀ w'' ≠ w, D_L.evalAt w'' t_ad = 1 := fun w'' hw'' ↦ Units.ext (QuaternionAlgebra.ext (by change (1 + New.singleAdele w _ : New.𝔸f L) w'' = 1; simp [hw'']) (by change (New.singleAdele w _ : New.𝔸f L) w'' = 0; simp [hw'']) (by change (New.singleAdele w _ : New.𝔸f L) w'' = 0; simp [hw'']) (by change (New.singleAdele w _ : New.𝔸f L) w'' = 0; simp [hw'']))
              have hgal1 : pL w' (galoisAdelic Q.D σ t_ad) = 1 := (by dsimp only [pL]; rw [factLAux_eval_galois Q σ rfl t_ad]; change GeneralLinearGroup.map _ (Units.map _ (D_L.evalAt _ t_ad)) = 1; rw [h1 _ hcom_ne, map_one, map_one]); rw [show pL w' t_ad = 1 by dsimp only [pL]; rw [h1 w' hw', map_one], inv_one, one_mul, hgal1, mul_one]
          exact Units.ext (QuaternionAlgebra.ext (Subtype.ext (funext fun w' ↦ congrArg (fun z : (D_L.atFinPlace w')ˣ ↦ z.val.re) (hev w'))) (Subtype.ext (funext fun w' ↦ congrArg (fun z : (D_L.atFinPlace w')ˣ ↦ z.val.imI) (hev w'))) (Subtype.ext (funext fun w' ↦ congrArg (fun z : (D_L.atFinPlace w')ˣ ↦ z.val.imJ) (hev w'))) (Subtype.ext (funext fun w' ↦ congrArg (fun z : (D_L.atFinPlace w')ˣ ↦ z.val.imK) (hev w'))))
        obtain ⟨a, ha, ha_eq⟩ := (SetLike.ext_iff.mp hcent.2.2.1 t_ad).mpr ht_ad_mem; exact ⟨pF u a, by change (pF u a)⁻¹ * γ_u * pF u a = γ_u; rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg (pF u) ha, by rw [← hbc u w hw a, ha_eq]; exact evalAt_quatLocEmb (D := D_L) t⟩
      · rintro _ ⟨h₀, hh₀, rfl⟩; have hσ_ι : GeneralLinearGroup.map σ_loc (ι_GL h₀) = ι_GL h₀ := (by dsimp only [ι_GL, σ_loc]; rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, factLAux_locMap_sigma_comp_incl σ hw hw hw_fix])
        have hcomm := factLAux_reg_cent_comm hι_reg (show ι_GL h₀ * ι_GL γ_u = ι_GL γ_u * ι_GL h₀ by rw [← map_mul, ← map_mul, factLAux_cent_comm hh₀]) hδγ_w; change (ι_GL h₀)⁻¹ * δ_w * GeneralLinearGroup.map σ_loc (ι_GL h₀) = δ_w; rw [hσ_ι, mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    have hcomp_eq : locTwistedCompactModCenter σ_loc δ_w = (locCompactModCenter γ_u).map ι_GL := by
      rw [locTwistedCompactModCenter, locCompactModCenter, Subgroup.map_sup, hcent_eq, MonoidHom.map_closure]; congr 1
      · refine le_antisymm ?_ ?_
        · rintro _ ⟨⟨z, rfl⟩, h₀, hh₀, heq⟩; have hinj := (New.locMap (algebraMap F L) hw).injective; have hij := fun i j ↦ congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val i j) heq
          have h01 : h₀.val 0 1 = 0 := hinj (by simpa [ι_GL] using hij 0 1); have h10 : h₀.val 1 0 = 0 := hinj (by simpa [ι_GL] using hij 1 0); have h0011 : h₀.val 0 0 = h₀.val 1 1 := hinj (by simpa [ι_GL] using (hij 0 0).trans (hij 1 1).symm)
          let z₀ := Units.mk0 (h₀.val 0 0) (fun h0 ↦ h₀.det_ne_zero (by simp [Matrix.det_fin_two, h0, h01])); exact ⟨h₀, ⟨⟨z₀, Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z₀, h01, h10, h0011]⟩, hh₀⟩, heq⟩
        · rintro _ ⟨_, ⟨⟨z₀, rfl⟩, hh₀⟩, rfl⟩; exact ⟨⟨Units.map (New.locMap (algebraMap F L) hw).toMonoidHom z₀, (factLAux_scalar_map _ _).symm⟩, _, hh₀, rfl⟩
      · obtain ⟨e_r, he_ne, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F L) hw; congr 1; ext t; constructor
        · rintro ⟨⟨h₀, hh₀, rfl⟩, htr, hdet⟩; have htr' : Valued.v h₀.val.trace ^ e_r ≤ 1 := (by rw [← he_pow]; simpa [ι_GL, Matrix.trace_fin_two] using htr); have hdet' : Valued.v h₀.val.det ^ e_r = 1 := (by rw [← he_pow]; simpa [ι_GL, Matrix.det_fin_two] using hdet); exact ⟨h₀, ⟨hh₀, (pow_le_one_iff he_ne).mp htr', le_antisymm ((pow_le_one_iff he_ne).mp hdet'.le) (le_of_not_gt fun hlt ↦ (pow_lt_one₀ zero_le hlt he_ne).ne' hdet'.symm)⟩, rfl⟩
        · rintro ⟨h₀, ⟨hh₀, htr, hdet⟩, rfl⟩; have h1 : (ι_GL h₀).val.trace = New.locMap (algebraMap F L) hw h₀.val.trace := (by simp [ι_GL, Matrix.trace_fin_two]); have h2 : (ι_GL h₀).val.det = New.locMap (algebraMap F L) hw h₀.val.det := (by simp [ι_GL, Matrix.det_fin_two]); exact ⟨⟨h₀, hh₀, rfl⟩, by rw [h1, he_pow]; exact pow_le_one' htr e_r, by rw [h2, he_pow, hdet, one_pow]⟩
    exact ⟨hgal_w, hnorm_w, hcent_eq, hcomp_eq⟩
  · intro mL γ_u δ_u diag; let w_of := fun i : Fin p ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w₀
    have hgal_i : ∀ g i, mL i (pL (w_of i) (galoisAdelic Q.D σ g)) = splitShift hp.pos (fun j ↦ mL j (pL (w_of j) g)) i := fun g i ↦ by
      let j : Fin p := ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩
      have hcom : (w_of i).comap σ.toRingHom = w_of j := by
        by_cases hlt : i.1 + 1 < p; · simp only [j, Nat.mod_eq_of_lt hlt, w_of, Function.iterate_succ_apply']
        · have hi1 : i.1 + 1 = p := (by omega); have hpow : ∀ n, ((New.FinPlace.comap σ.toRingHom)^[n]) w₀ = w₀.comap (σ ^ n).toRingHom := fun n ↦ (by induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ext y; rfl); rw [show j = ⟨0, hp.pos⟩ from Fin.ext (by simp [j, hi1])]; dsimp only [w_of]; rw [← Function.iterate_succ_apply' (New.FinPlace.comap σ.toRingHom) i.1 w₀, Nat.succ_eq_add_one, hi1, hpow p, (by rw [← hσ_ord, pow_orderOf_eq_one] : σ ^ p = 1)]; rfl
      have hcomp_symm : (e i).symm.toRingHom.comp (New.locMap σ.toRingHom hcom) = (e j).symm.toRingHom := by
        ext1 y; have he1 : New.locMap σ.toRingHom hcom ((e j).toRingHom ((e j).symm y)) = (e i).toRingHom ((e j).symm y) := (by change New.locMap σ.toRingHom hcom (e j ((e j).symm y)) = e i ((e j).symm y); rw [he j, he i]; exact RingHom.congr_fun (factLAux_locMap_sigma_comp_incl σ (hw_i i) (hw_i j) (by dsimp only [w_of] at hcom; exact hcom)) _)
        change New.locMap σ.toRingHom hcom ((e j) ((e j).symm y)) = (e i) ((e j).symm y) at he1; rw [(e j).apply_symm_apply] at he1; exact (e i).injective (by change (e i) ((e i).symm (New.locMap σ.toRingHom hcom y)) = (e i) ((e j).symm y); rw [(e i).apply_symm_apply]; exact he1)
      dsimp only [pL]; rw [factLAux_eval_galois Q σ hcom g]; change GeneralLinearGroup.map (e i).symm.toRingHom (GeneralLinearGroup.map (New.locMap σ.toRingHom hcom) _) = _; rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, hcomp_symm]; rfl
    have hnorm_split : splitNorm δ_u = γ_u := by
      let i0 : Fin p := ⟨0, hp.pos⟩; let eval_u : D_L.Carrierˣ →* GL (Fin 2) (New.LocField u) := { toFun := fun q ↦ mL i0 (pL (w_of i0) (D_L.diagEmb q)), map_one' := by dsimp only [D_L]; rw [map_one, hpL_one, map_one], map_mul' := fun a b ↦ by dsimp only [D_L]; rw [map_mul, hpL_mul, map_mul] }
      have hiter : ∀ (n : ℕ) (hn : n < p) (g : D_L.QuatAdelic), mL i0 (pL (w_of i0) (((galoisAdelic Q.D σ).toMonoidHom^[n]) g)) = mL ⟨n, hn⟩ (pL (w_of ⟨n, hn⟩) g) := fun n ↦ by induction n with | zero => intro _ _; rfl | succ n ih => intro hn g; rw [Function.iterate_succ_apply, ih (Nat.lt_of_succ_lt hn) ((galoisAdelic Q.D σ).toMonoidHom g)]; change mL ⟨n, _⟩ (pL (w_of ⟨n, _⟩) (galoisAdelic Q.D σ g)) = _; rw [hgal_i g ⟨n, Nat.lt_of_succ_lt hn⟩]; dsimp only [splitShift]; exact congrArg (fun k : Fin p ↦ mL k (pL (w_of k) g)) (Fin.ext (Nat.mod_eq_of_lt hn))
      have hgalA_pow : ∀ n x, ((galoisAdelic Q.D σ).toMonoidHom^[n]) (D_L.diagEmb x) = D_L.diagEmb (((galoisCarrier Q.D σ)^[n]) x) := fun n ↦ by induction n with | zero => intro _; rfl | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hgal_diag _
      have hgn : ∀ n : ℕ, globalTwistedNorm Q.D σ n δ = (List.ofFn fun i : Fin n ↦ galoisCarrier Q.D (σ ^ i.1) δ).prod := fun n ↦ by induction n with | zero => rw [globalTwistedNorm.eq_def]; dsimp only; simp [List.ofFn_zero] | succ n ih => have hp1 : ∀ k : ℕ, galoisCarrier Q.D σ (galoisCarrier Q.D (σ ^ k) δ) = galoisCarrier Q.D (σ ^ (k + 1)) δ := fun k ↦ (by exact Units.ext (QuaternionAlgebra.ext (by simp [galoisCarrier, pow_succ']) (by simp [galoisCarrier, pow_succ']) (by simp [galoisCarrier, pow_succ']) (by simp [galoisCarrier, pow_succ']))); rw [globalTwistedNorm.eq_def]; dsimp only; rw [ih, List.ofFn_succ, List.prod_cons, map_list_prod, List.map_ofFn]; simp only [Function.comp_def, hp1]; rfl
      have hδu_eq : δ_u = fun i : Fin p ↦ eval_u (galoisCarrier Q.D (σ ^ i.1) δ) := funext fun i ↦ (by dsimp only [δ_u, eval_u, MonoidHom.coe_mk, OneHom.coe_mk]; rw [← hgalC_pow i.1 δ, ← hgalA_pow i.1 δ, hiter i.1 i.2])
      dsimp only [splitNorm]; rw [hδu_eq, show (List.ofFn fun i : Fin p ↦ eval_u (galoisCarrier Q.D (σ ^ i.1) δ)) = (List.ofFn fun i : Fin p ↦ galoisCarrier Q.D (σ ^ i.1) δ).map eval_u by rw [List.map_ofFn]; rfl, ← MonoidHom.map_list_prod, ← hgn, hnorm]; change mL i0 (pL (w_of i0) (D_L.diagEmb γ_L)) = γ_u; rw [← hbc_diag, hbc u (w_of i0) (hw_i i0)]; exact Units.ext (Matrix.ext fun r c ↦ by change (e i0).symm (New.locMap (algebraMap F L) (hw_i i0) _) = _; rw [← he i0, (e i0).symm_apply_apply])
    have hδ_comm_u : ∀ i : Fin p, δ_u i * γ_u = γ_u * δ_u i := fun i ↦ by have h1 : mL i (pL (w_of i) (D_L.diagEmb γ_L)) = γ_u := (by rw [← hbc_diag, hbc u (w_of i) (hw_i i)]; exact Units.ext (Matrix.ext fun r c ↦ by change (e i).symm (New.locMap (algebraMap F L) (hw_i i) _) = _; rw [← he i, (e i).symm_apply_apply])); rw [← h1]; dsimp only [δ_u, w_of]; rw [← map_mul (mL i), ← map_mul (mL i), ← hpL_mul, ← hpL_mul, ← map_mul D_L.diagEmb, ← map_mul D_L.diagEmb, hδ_comm_γ]
    let P : ℕ → GL (Fin 2) (New.LocField u) := fun n ↦ ((List.ofFn δ_u).take n).prod; have hP_cent : ∀ n, P n * γ_u = γ_u * P n := fun n ↦ by suffices h : ∀ l : List (GL (Fin 2) (New.LocField u)), (∀ x ∈ l, x * γ_u = γ_u * x) → l.prod * γ_u = γ_u * l.prod from h _ fun x hx ↦ (by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.take_subset n _ hx); exact hδ_comm_u i); intro l hl; induction l with | nil => simp | cons a t ih => rw [List.prod_cons, mul_assoc, ih fun x hx ↦ hl x (by simp [hx]), ← mul_assoc, hl a (by simp), mul_assoc]
    have hsplit_cent : splitTwistedCentralizer hp.pos δ_u = (locCentralizer γ_u).map diag := by
      refine le_antisymm ?_ ?_
      · intro h hh; obtain ⟨hh0, hhi⟩ := (factLAux_splitCent_char hp.pos δ_u h).mp hh; rw [hnorm_split] at hh0; refine ⟨h ⟨0, hp.pos⟩, hh0, funext fun i ↦ ?_⟩; rw [hhi i]; have hcomm_P := factLAux_reg_cent_comm (hreg_u u) (factLAux_cent_comm hh0) (hP_cent i.1); change h ⟨0, hp.pos⟩ = (P i.1)⁻¹ * h ⟨0, hp.pos⟩ * P i.1; rw [mul_assoc (P i.1)⁻¹, hcomm_P, ← mul_assoc, inv_mul_cancel, one_mul]
      · rintro _ ⟨h₀, hh₀, rfl⟩; exact (factLAux_splitCent_char hp.pos δ_u (diag h₀)).mpr ⟨hnorm_split.symm ▸ hh₀, fun i ↦ by have hcomm_P := factLAux_reg_cent_comm (hreg_u u) (factLAux_cent_comm hh₀) (hP_cent i.1); change h₀ = (P i.1)⁻¹ * h₀ * P i.1; rw [mul_assoc (P i.1)⁻¹, hcomm_P, ← mul_assoc, inv_mul_cancel, one_mul]⟩
    have hsplit_comp : splitTwistedCompactModCenter hp.pos δ_u = (locCompactModCenter γ_u).map diag := by
      rw [splitTwistedCompactModCenter, locCompactModCenter, Subgroup.map_sup, hsplit_cent, MonoidHom.map_closure]; congr 1
      · exact le_antisymm (fun _ ⟨hz, h₀, hh₀, heq⟩ ↦ ⟨h₀, ⟨by simpa [diag, ← heq] using hz ⟨0, hp.pos⟩ (Set.mem_univ _), hh₀⟩, heq⟩) (fun _ ⟨h₀, ⟨hz, hh₀⟩, heq⟩ ↦ ⟨fun _ _ ↦ by simpa [diag, ← heq] using hz, ⟨h₀, hh₀, heq⟩⟩)
      · congr 1; ext t; exact ⟨fun ⟨⟨h₀, hh₀, heq⟩, hbd⟩ ↦ ⟨h₀, ⟨hh₀, by simpa [diag, ← heq] using hbd ⟨0, hp.pos⟩⟩, heq⟩, fun ⟨h₀, ⟨hh₀, hbd⟩, heq⟩ ↦ ⟨⟨h₀, hh₀, heq⟩, fun _ ↦ by simpa [diag, ← heq] using hbd⟩⟩
    exact ⟨hgal_i, hnorm_split, hsplit_cent, hsplit_comp⟩

/-- **Unramified unit-discriminant support uniqueness on `L`** (inert & split, all primes `p`). -/
theorem factLAux_unit_disc_support_L (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p) :
    (∀ u (w : New.FinPlace L) (hw : w.below F = u) (_ : w.q = u.q ^ p)
      (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (γ : GL (Fin 2) (New.LocField u)) (δ),
      γ ∈ locMaxCompact u → δ ∈ locMaxCompact w → Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1 →
      let σ_loc := New.locMap σ.toRingHom hw_fix; let H := locTwistedCentralizer σ_loc δ
      let ι_GL := GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
      let ZK := locCenter w ⊔ locMaxCompact w; IsLocalNormAt hw σ_loc p δ γ →
      H = (locCentralizer γ).map ι_GL → locTwistedCompactModCenter σ_loc δ =
        (locCompactModCenter γ).map ι_GL → H ⊓ ZK = locTwistedCompactModCenter σ_loc δ ∧
      ∀ g, g⁻¹ * δ * GeneralLinearGroup.map σ_loc g ∈ ZK → mk H ZK g = mk H ZK 1) ∧
    (∀ (u : New.FinPlace F) (δ : Fin p → GL (Fin 2) (New.LocField u)),
      let γ := splitNorm δ; (∀ i, δ i ∈ locMaxCompact u) →
      Valued.v (γ.val.trace ^ 2 - 4 * γ.val.det) = 1 →
      let H := splitTwistedCentralizer hp.pos δ
      let ZK := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔
        Subgroup.pi Set.univ (fun _ : Fin p ↦ locMaxCompact u)
      H ⊓ ZK = splitTwistedCompactModCenter hp.pos δ ∧ ∀ g,
        (∀ i : Fin p, (g i)⁻¹ * δ i * g ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ ∈
          locCenter u ⊔ locMaxCompact u) → mk H ZK g = mk H ZK 1) := by
  classical
  have _ := ‹NumberField.IsTotallyReal F›; have _ := ‹NumberField.IsTotallyReal L›
  have htest1 : ∀ {E : Type} [Field E] [NumberField E] (u : New.FinPlace E) (ω : (New.LocField u)ˣ →* ℂˣ) (hω : ∀ z, ω z = 1) (y : GL (Fin 2) (New.LocField u)), localDoubleCosetTestFn ω (locMaxCompact u) 1 y = if y ∈ locCenter u ⊔ locMaxCompact u then 1 else 0 := fun u ω hω y ↦ by
    have hiff : (∃ z : (New.LocField u)ˣ, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * y ∈ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) * {1} * (locMaxCompact u : Set (GL (Fin 2) (New.LocField u)))) ↔ y ∈ locCenter u ⊔ locMaxCompact u := (by rw [locCenter_sup_maxCompact_mem_iff]; exact exists_congr fun z ↦ by simp only [testFnAux_mem_doubleCoset, mul_one]; exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ h ▸ mul_mem ha hb, fun h ↦ ⟨_, h, 1, one_mem _, (mul_one _).symm⟩⟩)
    dsimp only [localDoubleCosetTestFn]; split_ifs with h1 h2 h2; exacts [by simp [hω], absurd (hiff.mp h1) h2, absurd (hiff.mpr h2) h1, rfl]
  refine ⟨fun u w hw hw_inert hw_fix γ δ hγ hδ hdisc ↦ ?_, fun u δ ↦ ?_⟩
  · intro σ_loc H ι_GL ZK hnorm hH hT₀; have hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det := fun h ↦ (by simp [h] at hdisc)
    have hHZK : H ⊓ ZK = locTwistedCompactModCenter σ_loc δ := by
      rw [hH, hT₀]; refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨t, ht, rfl⟩, htZK⟩; obtain ⟨z, k, hk, rfl⟩ := mem_locCenter_sup_iff.mp ((unram_locMap_mem_center_sup_maxCompact_iff hw hp hdeg hw_inert σ hσ_ord hw_fix t).mp htZK); have hzC : GeneralLinearGroup.scalar (Fin 2) z ∈ locCentralizer γ := (by change (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * γ * _ = γ; rw [← map_inv, GeneralLinearGroup.scalar_commute z⁻¹ γ, map_inv, mul_assoc, inv_mul_cancel, mul_one]); have hk_m := (locMaxCompact_mem_iff k).mp hk; exact ⟨GeneralLinearGroup.scalar (Fin 2) z * k, Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨⟨z, rfl⟩, hzC⟩) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨by simpa using (locCentralizer γ).mul_mem ((locCentralizer γ).inv_mem hzC) ht, by rw [Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hk_m.1 0 0) (hk_m.1 1 1)), hk_m.2⟩)), rfl⟩
      · rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨t, (sup_le inf_le_right ((Subgroup.closure_le _).mpr fun _ h ↦ h.1) : locCompactModCenter γ ≤ locCentralizer γ) ht, rfl⟩, (unram_locMap_mem_center_sup_maxCompact_iff hw hp hdeg hw_inert σ hσ_ord hw_fix t).mpr ((sup_le (inf_le_left.trans le_sup_left) ((Subgroup.closure_le _).mpr fun s ⟨hsC, hstr, hsdet⟩ ↦ Subgroup.mem_sup_right (factLAux_mem_locMaxCompact_of_cent_unit_disc hγ hdisc hsC hstr hsdet)) : locCompactModCenter γ ≤ _) ht)⟩
    refine ⟨hHZK, fun g hg ↦ ?_⟩
    have hcomm_H : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := (by rw [hH]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← map_mul, ← map_mul, factLAux_reg_cent_comm hreg (factLAux_cent_comm ha) (factLAux_cent_comm hb)])
    let Φ : DoubleCoset.Quotient (H : Set _) (ZK : Set _) → ℂ := fun q ↦ localDoubleCosetTestFn ((1 : (New.LocField u)ˣ →* ℂˣ).comp (localNormAt hw)) (locMaxCompact w) 1 (q.out⁻¹ * δ * GeneralLinearGroup.map σ_loc q.out); have hΦ_eq : ∀ q, Φ q = if q.out⁻¹ * δ * GeneralLinearGroup.map σ_loc q.out ∈ ZK then 1 else 0 := fun q ↦ htest1 w _ (fun _ ↦ rfl) _
    have hσ_ZK : ∀ {k}, k ∈ ZK → GeneralLinearGroup.map σ_loc k ∈ ZK := fun {k} hk ↦ by obtain ⟨z, k₀, hk₀, rfl⟩ := mem_locCenter_sup_iff.mp hk; have hv_σ := New.v_locMap_eq_of_surjective σ.toRingHom hw_fix σ.surjective; rw [map_mul, factLAux_scalar_map]; exact mul_mem (Subgroup.mem_sup_left ⟨Units.map σ_loc.toMonoidHom z, rfl⟩) (Subgroup.mem_sup_right ((locMaxCompact_mem_iff _).mpr ⟨fun i j ↦ by rw [GeneralLinearGroup.map_apply, hv_σ]; exact ((locMaxCompact_mem_iff _).mp hk₀).1 i j, by rw [show (GeneralLinearGroup.map σ_loc k₀).val.det = σ_loc k₀.val.det by simp [Matrix.det_fin_two], hv_σ]; exact ((locMaxCompact_mem_iff _).mp hk₀).2⟩))
    have hmem_ZK : ∀ {x}, x⁻¹ * δ * GeneralLinearGroup.map σ_loc x ∈ ZK → (DoubleCoset.mk H ZK x).out⁻¹ * δ * GeneralLinearGroup.map σ_loc (DoubleCoset.mk H ZK x).out ∈ ZK := fun {x} hx ↦ by obtain ⟨h, hh, k, hk, hq⟩ := DoubleCoset.mk_out_eq_mul H ZK x; rw [show (DoubleCoset.mk H ZK x).out⁻¹ * δ * GeneralLinearGroup.map σ_loc (DoubleCoset.mk H ZK x).out = k⁻¹ * (x⁻¹ * (h⁻¹ * δ * GeneralLinearGroup.map σ_loc h) * GeneralLinearGroup.map σ_loc x) * GeneralLinearGroup.map σ_loc k by rw [hq, mul_inv_rev, mul_inv_rev, map_mul, map_mul]; group, show h⁻¹ * δ * GeneralLinearGroup.map σ_loc h = δ from hh]; exact ZK.mul_mem (ZK.mul_mem (ZK.inv_mem hk) hx) (hσ_ZK hk)
    have hsupp_pos := localTwistedOrbitalSum_support_finite_and_commensurable hw hp hdeg σ hσ_ord hw_fix γ δ hnorm hreg (locMaxCompact w) (heckeOpsAux_isOpen_isCompact_locMaxCompact w).1 (heckeOpsAux_isOpen_isCompact_locMaxCompact w).2 1
    have hfin : {x : DoubleCoset.Quotient (H : Set (GL (Fin 2) (New.LocField w))) (ZK : Set (GL (Fin 2) (New.LocField w))) | ∃ z, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * δ * GeneralLinearGroup.map σ_loc x.out) ∈ (locMaxCompact w : Set (GL (Fin 2) (New.LocField w))) * {1} * (locMaxCompact w : Set (GL (Fin 2) (New.LocField w)))}.Finite := hsupp_pos.1
    have hsupp : {q | Φ q ≠ 0}.Finite := by refine hfin.subset ?_; intro q hq; have hq' : Φ q ≠ 0 := hq; rw [hΦ_eq] at hq'; obtain ⟨z, kz, hkz, hkeq⟩ := mem_locCenter_sup_iff.mp (by by_contra hnot; exact hq' (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)); exact ⟨z, testFnAux_mem_doubleCoset.mpr ⟨kz, hkz, 1, one_mem _, by rw [hkeq]; simp only [mul_one, inv_mul_cancel_left]⟩⟩
    have hsum : (∑ᶠ q : DoubleCoset.Quotient (H : Set (GL (Fin 2) (New.LocField w))) (ZK : Set (GL (Fin 2) (New.LocField w))), let S_q := H ⊓ (ConjAct.toConjAct q.out • ZK); ((locTwistedCompactModCenter σ_loc δ).relIndex S_q : ℂ)⁻¹ * (S_q.relIndex (locTwistedCompactModCenter σ_loc δ) : ℂ) * Φ q) = 1 := by
      change localTwistedOrbitalSum σ_loc H (locTwistedCompactModCenter σ_loc δ) (locMaxCompact w) (localDoubleCosetTestFn ((1 : (New.LocField u)ˣ →* ℂˣ).comp (localNormAt hw)) (locMaxCompact w) 1) δ = 1
      have hdvd : (2 * (p : ℤ)) ∣ (Valued.v γ.val.det).log := (by rw [((locMaxCompact_mem_iff γ).mp hγ).2, WithZero.log_one]; exact dvd_zero _); have hO := localOrbitalSum_eq_one_of_unit_disc (1 : (New.LocField u)ˣ →* ℂˣ) (fun _ _ ↦ rfl) γ hγ hdisc
      by_cases hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0
      · have hm := unramified_unit_elliptic_matching hw hp hdeg hw_inert σ hσ_ord hw_fix 1 (fun _ _ ↦ rfl) γ δ hnorm hreg hellip; rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hdvd hn), hO] at hm
      · push Not at hellip; obtain ⟨μ₀, hroot⟩ := hellip; let μ₂ := γ.val.trace - μ₀; have hμ_ne : μ₀ ≠ μ₂ := fun heq ↦ hreg <| by have htr : γ.val.trace = 2 * μ₀ := (by dsimp [μ₂] at heq; linear_combination -heq); linear_combination -4 * hroot + (γ.val.trace - 2 * μ₀) * htr
        have hprod : μ₀ * μ₂ = γ.val.det := (by dsimp [μ₂]; linear_combination -hroot); let u₁ := Units.mk0 μ₀ fun h0 ↦ γ.det_ne_zero (by rw [← hprod, h0, zero_mul]); let u₂ := Units.mk0 μ₂ fun h0 ↦ γ.det_ne_zero (by rw [← hprod, h0, mul_zero])
        have hmk : ∀ P : Matrix (Fin 2) (Fin 2) (New.LocField u), P.det ≠ 0 → γ.val * P = P * (TauCeti.diagGL ![u₁, u₂]).val → ∃ h : GL (Fin 2) (New.LocField u), h⁻¹ * γ * h = TauCeti.diagGL ![u₁, u₂] := fun P hP hAP ↦ ⟨GeneralLinearGroup.mkOfDetNeZero P hP, by rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact Units.ext hAP⟩
        have hdg : (TauCeti.diagGL ![u₁, u₂]).val = !![μ₀, 0; 0, μ₂] := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u₁, u₂]
        have htr := Matrix.trace_fin_two γ.val; have hdt := Matrix.det_fin_two γ.val; rw [htr, hdt] at hroot; have he1 : γ.val 0 1 * γ.val 1 0 = (μ₀ - γ.val 0 0) * (μ₀ - γ.val 1 1) := (by linear_combination -hroot); have he2 : γ.val 0 1 * γ.val 1 0 = (μ₂ - γ.val 0 0) * (μ₂ - γ.val 1 1) := (by dsimp [μ₂]; rw [htr]; linear_combination -hroot)
        have hdiag : ∃ (h : GL (Fin 2) (New.LocField u)) (u₁ u₂ : (New.LocField u)ˣ), u₁ ≠ u₂ ∧ h⁻¹ * γ * h = TauCeti.diagGL ![u₁, u₂] := by
          have hu_ne : u₁ ≠ u₂ := fun h ↦ hμ_ne (congrArg Units.val h); by_cases hb : γ.val 0 1 ≠ 0
          · refine (hmk !![γ.val 0 1, γ.val 0 1; μ₀ - γ.val 0 0, μ₂ - γ.val 0 0] (fun h0 ↦ hb (mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne.symm) <| by rw [Matrix.det_fin_two] at h0; dsimp at h0; linear_combination h0)) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩; rw [hdg]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp) <;> [ring; ring; (rw [mul_comm (γ.val 1 0), he1]; ring); (rw [mul_comm (γ.val 1 0), he2]; ring)]
          · rw [not_not] at hb; by_cases hc : γ.val 1 0 ≠ 0
            · refine (hmk !![μ₀ - γ.val 1 1, μ₂ - γ.val 1 1; γ.val 1 0, γ.val 1 0] (fun h0 ↦ hc (mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne) <| by rw [Matrix.det_fin_two] at h0; dsimp at h0; linear_combination h0)) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩; have h01' : (μ₀ - γ.val 0 0) * (μ₀ - γ.val 1 1) = 0 := (by rw [← he1, hb, zero_mul]); have h02' : (μ₂ - γ.val 0 0) * (μ₂ - γ.val 1 1) = 0 := (by rw [← he2, hb, zero_mul]); rw [hdg]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp; try rw [hb]) <;> [linear_combination -h01'; linear_combination -h02'; ring; ring]
            · rw [not_not] at hc; rw [hb, zero_mul, sub_zero] at hroot; have hγm : γ.val = !![γ.val 0 0, 0; 0, γ.val 1 1] := Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> first | rfl | exact hb | exact hc
              rcases mul_eq_zero.mp (by linear_combination hroot : (μ₀ - γ.val 0 0) * (μ₀ - γ.val 1 1) = 0) with h00 | h11
              · refine (hmk !![1, 0; 0, 1] (by norm_num [Matrix.det_fin_two]) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩; rw [hdg, hγm]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [μ₂]; rw [sub_eq_zero.mp h00]) <;> [ring; ring; ring; (rw [htr]; ring)]
              · refine (hmk !![0, 1; 1, 0] (by norm_num [Matrix.det_fin_two]) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩; rw [hdg, hγm]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [μ₂]; rw [sub_eq_zero.mp h11]) <;> [ring; (rw [htr]; ring); ring; ring]
        have hm := unramified_unit_split_matching hw hp hdeg hw_inert σ hσ_ord hw_fix 1 (fun _ _ ↦ rfl) γ δ hnorm hdiag; rwa [hO] at hm
    exact factLAux_unique_doubleCoset_of_sum_eq_one H ZK _ hcomm_H hHZK Φ (fun q ↦ by rw [hΦ_eq]; split_ifs <;> simp) (by rw [hΦ_eq]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hmem_ZK (by simpa using Subgroup.mem_sup_right hδ)) hn) hsupp hsupp_pos.2 hsum (by rw [hΦ_eq]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hmem_ZK hg) hn)
  · intro γ hδ hdisc H ZK; have hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det := fun h ↦ (by simp [h] at hdisc); have hγ_mem : γ ∈ locMaxCompact u := factLAux_list_prod_mem _ _ fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hδ i
    let P : ℕ → GL (Fin 2) (New.LocField u) := fun n ↦ ((List.ofFn δ).take n).prod; have hP_mem : ∀ n, P n ∈ locMaxCompact u := fun n ↦ factLAux_list_prod_mem _ _ fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.take_subset n _ hx); exact hδ i
    have hZK_le : ZK ≤ Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u ⊔ locMaxCompact u) := sup_le (fun _ hf _ hi ↦ Subgroup.mem_sup_left (hf _ hi)) (fun _ hf _ hi ↦ Subgroup.mem_sup_right (hf _ hi))
    have hHZK : H ⊓ ZK = splitTwistedCompactModCenter hp.pos δ := by
      refine le_antisymm ?_ (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left)) ((Subgroup.closure_le _).mpr fun t ⟨htH, hbd⟩ ↦ ⟨htH, Subgroup.mem_sup_right fun i _ ↦ ?_⟩))
      · rintro t ⟨htH, htZK⟩; obtain ⟨hh0, hhi⟩ := (factLAux_splitCent_char hp.pos δ t).mp htH; obtain ⟨z, k, hk, hk_eq⟩ := mem_locCenter_sup_iff.mp (hZK_le htZK ⟨0, hp.pos⟩ (Set.mem_univ _))
        have hzC : GeneralLinearGroup.scalar (Fin 2) z ∈ locCentralizer γ := (by change (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * γ * _ = γ; rw [← map_inv, GeneralLinearGroup.scalar_commute z⁻¹ γ, map_inv, mul_assoc, inv_mul_cancel, mul_one]); have hkC : k ∈ locCentralizer γ := (by rw [hk_eq, ← mul_assoc, inv_mul_cancel, one_mul] : k = (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * t ⟨0, hp.pos⟩) ▸ (locCentralizer γ).mul_mem ((locCentralizer γ).inv_mem hzC) hh0
        have hk_m := (locMaxCompact_mem_iff k).mp hk; let tz : Fin p → GL (Fin 2) (New.LocField u) := fun _ ↦ GeneralLinearGroup.scalar (Fin 2) z; let tk : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦ (P i.1)⁻¹ * k * P i.1; rw [show t = tz * tk from funext fun i ↦ by rw [Pi.mul_apply, hhi i, hk_eq]; dsimp only [tz, tk, P]; rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute z]; group]; have htk0 : tk ⟨0, hp.pos⟩ = k := (by simp [tk, P])
        refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨fun _ _ ↦ ⟨z, rfl⟩, (factLAux_splitCent_char hp.pos δ tz).mpr ⟨hzC, fun i ↦ by dsimp only [tz]; rw [← GeneralLinearGroup.scalar_commute z _, mul_assoc, inv_mul_cancel, mul_one]⟩⟩) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨(factLAux_splitCent_char hp.pos δ tk).mpr ⟨htk0.symm ▸ hkC, fun i ↦ by rw [htk0]⟩, fun i ↦ ?_⟩))
        exact ⟨by dsimp only [tk]; rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, mul_inv_cancel_left, Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hk_m.1 0 0) (hk_m.1 1 1)), by dsimp only [tk]; rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]; exact hk_m.2⟩
      · obtain ⟨ht0, hti⟩ := (factLAux_splitCent_char hp.pos δ t).mp htH; rw [hti i]; exact mul_mem (mul_mem (inv_mem (hP_mem i.1)) (factLAux_mem_locMaxCompact_of_cent_unit_disc hγ_mem hdisc ht0 (hbd ⟨0, hp.pos⟩).1 (hbd ⟨0, hp.pos⟩).2)) (hP_mem i.1)
    refine ⟨hHZK, fun g hg ↦ ?_⟩
    have hcomm_H : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := fun a ha b hb ↦ by obtain ⟨ha0, hai⟩ := (factLAux_splitCent_char hp.pos δ a).mp ha; obtain ⟨hb0, hbi⟩ := (factLAux_splitCent_char hp.pos δ b).mp hb; have h0 := factLAux_reg_cent_comm hreg (factLAux_cent_comm ha0) (factLAux_cent_comm hb0); funext i; simp only [Pi.mul_apply, hai i, hbi i]; rw [show ((List.ofFn δ).take i.1).prod⁻¹ * a ⟨0, hp.pos⟩ * ((List.ofFn δ).take i.1).prod * (((List.ofFn δ).take i.1).prod⁻¹ * b ⟨0, hp.pos⟩ * ((List.ofFn δ).take i.1).prod) = ((List.ofFn δ).take i.1).prod⁻¹ * (a ⟨0, hp.pos⟩ * b ⟨0, hp.pos⟩) * ((List.ofFn δ).take i.1).prod by group, h0]; group
    let Φ_loc : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ := fun m ↦ localDoubleCosetTestFn (1 : (New.LocField u)ˣ →* ℂˣ) (locMaxCompact u) 1 (m ⟨0, hp.pos⟩) * ∏ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn (1 : (New.LocField u)ˣ →* ℂˣ) (locMaxCompact u) 1 (m i.1); let Φ : DoubleCoset.Quotient (H : Set _) (ZK : Set _) → ℂ := fun q ↦ Φ_loc (q.out⁻¹ * δ * splitShift hp.pos q.out)
    have hΦ_eq : ∀ q, Φ q = if ∀ i : Fin p, (q.out⁻¹ * δ * splitShift hp.pos q.out) i ∈ locCenter u ⊔ locMaxCompact u then 1 else 0 := fun q ↦ by
      dsimp only [Φ, Φ_loc]; simp_rw [htest1 u 1 (fun _ ↦ rfl)]
      by_cases hall : ∀ i : Fin p, (q.out⁻¹ * δ * splitShift hp.pos q.out) i ∈ locCenter u ⊔ locMaxCompact u
      · have h1 : ∀ i : Fin p, (if (q.out⁻¹ * δ * splitShift hp.pos q.out) i ∈ locCenter u ⊔ locMaxCompact u then (1 : ℂ) else 0) = 1 := fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall i) h; rw [h1, Finset.prod_eq_one (fun j _ ↦ h1 j.1), one_mul, ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      · push Not at hall; obtain ⟨i, hi⟩ := hall; have hr : (if ∀ i : Fin p, (q.out⁻¹ * δ * splitShift hp.pos q.out) i ∈ locCenter u ⊔ locMaxCompact u then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.mpr fun h' ↦ absurd (h' i) hi; rw [hr]
        by_cases hi0 : i.1 = 0; · have hzero : i = ⟨0, hp.pos⟩ := Fin.ext hi0; subst hzero; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hi, zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi0⟩ : {j : Fin p // j.1 ≠ 0})) (ite_eq_right_iff.mpr fun h' ↦ absurd h' hi), mul_zero]
    have hmem_ZK : ∀ {x : Fin p → GL (Fin 2) (New.LocField u)}, (∀ i : Fin p, (x i)⁻¹ * δ i * x ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ ∈ locCenter u ⊔ locMaxCompact u) → ∀ i : Fin p, ((DoubleCoset.mk H ZK x).out⁻¹ * δ * splitShift hp.pos (DoubleCoset.mk H ZK x).out) i ∈ locCenter u ⊔ locMaxCompact u := fun {x} hx i ↦ by obtain ⟨h, hh, k, hk, hq⟩ := DoubleCoset.mk_out_eq_mul H ZK x; have hk' := hZK_le hk; rw [show ((DoubleCoset.mk H ZK x).out⁻¹ * δ * splitShift hp.pos (DoubleCoset.mk H ZK x).out) i = (k i)⁻¹ * ((x i)⁻¹ * ((h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩) * x ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩) * k ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ by simp only [Pi.mul_apply, Pi.inv_apply, splitShift, hq, mul_inv_rev]; group, show (h i)⁻¹ * δ i * h ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ = δ i from congrFun hh i]; exact mul_mem (mul_mem (inv_mem (hk' i (Set.mem_univ i))) (hx i)) (hk' _ (Set.mem_univ _))
    have hsupp_pos := splitTwistedOrbitalSum_support_finite_and_commensurable hp.pos δ hreg (locMaxCompact u) (heckeOpsAux_isOpen_isCompact_locMaxCompact u).1 (heckeOpsAux_isOpen_isCompact_locMaxCompact u).2 1
    have hfin : {x : DoubleCoset.Quotient (H : Set (Fin p → GL (Fin 2) (New.LocField u))) (ZK : Set (Fin p → GL (Fin 2) (New.LocField u))) | ∀ i : Fin p, ∃ z, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * δ * splitShift hp.pos x.out) i ∈ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) * {(1 : Fin p → GL (Fin 2) (New.LocField u)) i} * (locMaxCompact u : Set (GL (Fin 2) (New.LocField u)))}.Finite := hsupp_pos.1
    have hsupp : {q | Φ q ≠ 0}.Finite := by refine hfin.subset ?_; intro q hq; have hq' : Φ q ≠ 0 := hq; rw [hΦ_eq] at hq'; have hmem : ∀ i, (q.out⁻¹ * δ * splitShift hp.pos q.out) i ∈ locCenter u ⊔ locMaxCompact u := (by by_contra hnot; exact hq' (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)); intro i; obtain ⟨z, kz, hkz, hkeq⟩ := mem_locCenter_sup_iff.mp (hmem i); exact ⟨z, testFnAux_mem_doubleCoset.mpr ⟨kz, hkz, 1, one_mem _, by rw [hkeq]; simp only [Pi.one_apply, mul_one, inv_mul_cancel_left]⟩⟩
    have hsum : (∑ᶠ q : DoubleCoset.Quotient (H : Set (Fin p → GL (Fin 2) (New.LocField u))) (ZK : Set (Fin p → GL (Fin 2) (New.LocField u))), let S_q := H ⊓ (ConjAct.toConjAct q.out • ZK); ((splitTwistedCompactModCenter hp.pos δ).relIndex S_q : ℂ)⁻¹ * (S_q.relIndex (splitTwistedCompactModCenter hp.pos δ) : ℂ) * Φ q) = 1 := (by have hm := split_local_orbital_matching hp 1 (locMaxCompact u) 1 (fun _ _ ↦ rfl) δ hreg; rw [localOrbitalSum_eq_one_of_unit_disc 1 (fun _ _ ↦ rfl) γ hγ_mem hdisc] at hm; exact hm)
    exact factLAux_unique_doubleCoset_of_sum_eq_one H ZK _ hcomm_H hHZK Φ (fun q ↦ by rw [hΦ_eq]; split_ifs <;> simp) (by rw [hΦ_eq]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hmem_ZK fun i ↦ by simpa using Subgroup.mem_sup_right (hδ i)) hn) hsupp hsupp_pos.2 hsum (by rw [hΦ_eq]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hmem_ZK hg) hn)
end OrbitalFactorizationLAux
end Lib.HilbertGalois.BaseChange
