module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.LocalWildNormTransfer
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportComm
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportOrd
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Support finiteness for non-split twisted local orbital sums

Proves `localSupportAux_localTwisted_support_finite`: only finitely many double cosets in
`locTwistedCentralizer σ_loc δ \ GL₂(L_w) / (Z_w ⊔ K)` have `x⁻¹ δ σ_loc(x) ∈ Z_w · K g₀ K`,
reducing via `locTwistedNorm` to `QuatOrbitalLocalSupportOrd` and analyzing the finite fiber in
`locCentralizer (locTwistedNorm σ_loc p δ)`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalSupportTwisted

section BaseLemmas
variable {L : Type} [Field L] [NumberField L]

private lemma locTwistedNorm_scalar_mul {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w)
    (n : ℕ) (z : (New.LocField w)ˣ) (g : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm τ n (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (∏ i ∈ Finset.range n, Units.map (τ ^ i).toMonoidHom z) * locTwistedNorm τ n g := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    have hsc (c : (New.LocField w)ˣ) : Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map τ.toMonoidHom c) := Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    rw [locTwistedNorm, ih, map_mul, hsc, map_prod]
    simp_rw [show ∀ i, Units.map τ.toMonoidHom (Units.map (τ ^ i).toMonoidHom z) = Units.map (τ ^ (i + 1)).toMonoidHom z from fun i ↦ Units.ext (by simp [pow_succ'])]
    rw [mul_assoc, ← mul_assoc g, ← Matrix.GeneralLinearGroup.scalar_commute _ g, mul_assoc, ← mul_assoc, ← map_mul]
    congr 2; rw [mul_comm z]; nth_rw 2 [← show Units.map (τ ^ 0).toMonoidHom z = z from Units.ext (by simp)]; rw [← Finset.prod_range_succ' (fun i ↦ Units.map (τ ^ i).toMonoidHom z) n]

private lemma continuous_gl_entry {w : New.FinPlace L} (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ g.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.val))

private lemma continuous_gl_map {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w) (hτ : Continuous τ) :
    Continuous (Matrix.GeneralLinearGroup.map τ : GL (Fin 2) (New.LocField w) → GL (Fin 2) (New.LocField w)) :=
  Units.continuous_iff.mpr
    ⟨by change Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ fun i j ↦ τ (g.val i j)); exact continuous_pi fun i ↦ continuous_pi fun j ↦ hτ.comp (continuous_gl_entry i j),
     by change Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ fun i j ↦ τ ((g⁻¹).val i j)); exact continuous_pi fun i ↦ continuous_pi fun j ↦ hτ.comp ((continuous_gl_entry i j).comp continuous_inv)⟩

private lemma continuous_locTwistedNorm {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w) (hτ : Continuous τ) (n : ℕ) :
    Continuous (locTwistedNorm τ n : GL (Fin 2) (New.LocField w) → GL (Fin 2) (New.LocField w)) := by
  induction n with | zero => simpa [locTwistedNorm] using continuous_const | succ _ ih => exact continuous_id.mul ((continuous_gl_map τ hτ).comp ih)

private lemma isOpen_doubleCoset_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G) (hK : IsOpen (K : Set G)) (g : G) : IsOpen ((K : Set G) * {g} * (K : Set G)) :=
  (by rw [show (K : Set G) * {g} = (fun k ↦ k * g) '' (K : Set G) by ext x; simp]; exact (Homeomorph.mulRight g).isOpen_image.mpr hK : IsOpen ((K : Set G) * {g})).mul_right

private lemma trace_conj_gl' {K : Type*} [Field K] (h g : GL (Fin 2) K) : (h⁻¹ * g * h).val.trace = g.val.trace := by rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
private lemma det_conj_gl' {K : Type*} [Field K] (h g : GL (Fin 2) K) : (h⁻¹ * g * h).val.det = g.val.det := by rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
private lemma conj_scalar_cancel {K : Type*} [Field K] (z : Kˣ) (a : GL (Fin 2) K) : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * a * Matrix.GeneralLinearGroup.scalar (Fin 2) z = a := by rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
private lemma scalar_mem_locCenter_inf {w : New.FinPlace L} (γ_w : GL (Fin 2) (New.LocField w)) (z : (New.LocField w)ˣ) : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locCenter w ⊓ locCentralizer γ_w := ⟨⟨z, rfl⟩, conj_scalar_cancel z γ_w⟩

private lemma locCentralizer_comm {w : New.FinPlace L} {γ_w : GL (Fin 2) (New.LocField w)} (hreg : γ_w.val.trace ^ 2 ≠ 4 * γ_w.val.det) (s₁ s₂ : locCentralizer γ_w) : s₁ * s₂ = s₂ * s₁ := by
  have hspan (s : locCentralizer γ_w) : ∃ c r : New.LocField w, s.val.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r • γ_w.val :=
    (regular_centralizer_eq_span γ_w hreg s.val.val).mp <| by simpa [Units.val_mul] using (congrArg Units.val (show γ_w * s.val = s.val * γ_w by rw [show γ_w * s.val = s.val * (s.val⁻¹ * γ_w * s.val) by group, show s.val⁻¹ * γ_w * s.val = γ_w from s.prop])).symm
  obtain ⟨c₁, r₁, h₁⟩ := hspan s₁; obtain ⟨c₂, r₂, h₂⟩ := hspan s₂; refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, h₁, h₂]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma mem_sup_of_comm {H : Type*} [Group H] (hcomm : ∀ a b : H, a * b = b * a) {A B : Subgroup H} {x : H} : x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  let P : Subgroup H :=
    { carrier := {y | ∃ a ∈ A, ∃ b ∈ B, a * b = y}, one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩,
      mul_mem' := by rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩; exact ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, by rw [← mul_assoc, mul_assoc a₁, hcomm a₂ b₁]; group⟩,
      inv_mem' := by rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, by rw [mul_inv_rev, hcomm]⟩ }
  exact ⟨fun hx ↦ (sup_le (fun a ha ↦ ⟨a, ha, 1, B.one_mem, mul_one a⟩) (fun b hb ↦ ⟨1, A.one_mem, b, hb, one_mul b⟩) : A ⊔ B ≤ P) hx, fun ⟨a, ha, b, hb, hab⟩ ↦ hab ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)⟩

private lemma finite_image_quot_of_cosets {H : Type*} [Group H] {T₀ S_a H_tw : Subgroup H} (hfin : Finite (T₀ ⧸ S_a.subgroupOf T₀))
    {E : Set H} (hE : ((QuotientGroup.mk : H → H ⧸ T₀) '' E).Finite) : ((QuotientGroup.mk : H → H ⧸ (H_tw ⊔ S_a)) '' E).Finite := by
  refine ((hE.prod Set.finite_univ).image (fun p : (H ⧸ T₀) × (T₀ ⧸ S_a.subgroupOf T₀) ↦ QuotientGroup.mk (s := H_tw ⊔ S_a) (p.1.out * p.2.out.val))).subset ?_
  rintro _ ⟨x, hx, rfl⟩; let c : H ⧸ T₀ := QuotientGroup.mk x; let t : T₀ := ⟨c.out⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq c)⟩; let d : T₀ ⧸ S_a.subgroupOf T₀ := QuotientGroup.mk t
  have hdt : d.out⁻¹ * t ∈ S_a.subgroupOf T₀ := QuotientGroup.eq.mp (Quotient.out_eq d)
  refine ⟨(c, d), ⟨⟨x, hx, rfl⟩, Set.mem_univ _⟩, QuotientGroup.eq.mpr ?_⟩; rw [show (c.out * d.out.val)⁻¹ * x = (d.out⁻¹ * t).val by simp [t, mul_assoc]]; exact Subgroup.mem_sup_right hdt

private lemma finite_quot_of_sup_T0 {H : Type*} [Group H] (hcomm : ∀ a b : H, a * b = b * a)
    {T₀ S_a H_tw : Subgroup H} (hfin_S : Finite (T₀ ⧸ S_a.subgroupOf T₀)) (hfin : Finite (H ⧸ (H_tw ⊔ T₀))) : Finite (H ⧸ (H_tw ⊔ S_a)) := by
  refine Finite.of_surjective (fun p : (H ⧸ (H_tw ⊔ T₀)) × (T₀ ⧸ S_a.subgroupOf T₀) ↦ QuotientGroup.mk (s := H_tw ⊔ S_a) (p.1.out * p.2.out.val)) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; let c : H ⧸ (H_tw ⊔ T₀) := QuotientGroup.mk x
  obtain ⟨h, hh, t, ht, hht⟩ := (mem_sup_of_comm hcomm).mp (QuotientGroup.eq.mp (Quotient.out_eq c))
  let d : T₀ ⧸ S_a.subgroupOf T₀ := QuotientGroup.mk ⟨t, ht⟩; have hdt : d.out⁻¹ * ⟨t, ht⟩ ∈ S_a.subgroupOf T₀ := QuotientGroup.eq.mp (Quotient.out_eq d)
  refine ⟨(c, d), QuotientGroup.eq.mpr ?_⟩; rw [show (c.out * d.out.val)⁻¹ * x = h * (d.out⁻¹ * ⟨t, ht⟩).val by rw [mul_inv_rev, mul_assoc, ← hht, ← mul_assoc, hcomm d.out.val⁻¹ h, mul_assoc]; rfl]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hdt)

private def vExp {w : New.FinPlace L} {x : New.LocField w} (hx : x ≠ 0) : ℤ := Multiplicative.toAdd (WithZero.unzero ((Valuation.ne_zero_iff Valued.v).mpr hx))
private lemma vExp_spec {w : New.FinPlace L} {x : New.LocField w} (hx : x ≠ 0) : Valued.v x = WithZero.exp (vExp hx) := (WithZero.coe_unzero ((Valuation.ne_zero_iff Valued.v).mpr hx)).symm

private lemma diag_of_conj_cent {w : New.FinPlace L} {γ_w y : GL (Fin 2) (New.LocField w)} {u₁ u₂ : (New.LocField w)ˣ} (hy : y⁻¹ * γ_w * y = TauCeti.diagGL ![u₁, u₂]) (hne : u₁ ≠ u₂) (s : locCentralizer γ_w) :
    let s' := y⁻¹ * s.val * y; s'.val 0 1 = 0 ∧ s'.val 1 0 = 0 ∧ s'.val 0 0 * s'.val 1 1 ≠ 0 := by
  intro s'; have hd := (mem_locCentralizer_diagGL_iff hne).mp (show s' ∈ locCentralizer (TauCeti.diagGL ![u₁, u₂]) by change s'⁻¹ * _ * s' = _; rw [← hy]; calc (y⁻¹ * s.val * y)⁻¹ * (y⁻¹ * γ_w * y) * (y⁻¹ * s.val * y) = y⁻¹ * (s.val⁻¹ * γ_w * s.val) * y := by group
    _ = y⁻¹ * γ_w * y := by rw [show s.val⁻¹ * γ_w * s.val = γ_w from s.prop])
  refine ⟨hd.1, hd.2, ?_⟩; rw [← show s'.val.det = s'.val 0 0 * s'.val 1 1 by simp [Matrix.det_fin_two, hd.1, hd.2]]; exact s'.det.ne_zero

private lemma inv_val_diag {K : Type*} [Field K] (g : GL (Fin 2) K) (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0) (h0 : g.val 0 0 ≠ 0) (h1 : g.val 1 1 ≠ 0) : (g⁻¹).val = !![(g.val 0 0)⁻¹, 0; 0, (g.val 1 1)⁻¹] := by
  have hm : g.val * !![(g.val 0 0)⁻¹, 0; 0, (g.val 1 1)⁻¹] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h0, h1]
  simpa [← Matrix.mul_assoc, ← Units.val_mul] using (congrArg (fun X ↦ (g⁻¹).val * X) hm).symm

private lemma diagGL_comm_diag {K : Type*} [Field K] (M D : GL (Fin 2) K) (hM01 : M.val 0 1 = 0) (hM10 : M.val 1 0 = 0) (hD01 : D.val 0 1 = 0) (hD10 : D.val 1 0 = 0) : D⁻¹ * M * D = M := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]; refine Units.ext (Matrix.ext fun i j ↦ ?_); rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [hM01, hM10, hD01, hD10, mul_comm]

private lemma antidiag_conj_diag {K : Type*} [Field K] (M s' : GL (Fin 2) K) (hM00 : M.val 0 0 = 0) (hM11 : M.val 1 1 = 0) (hs01 : s'.val 0 1 = 0) (hs10 : s'.val 1 0 = 0) (ha : s'.val 0 0 ≠ 0) (hb : s'.val 1 1 ≠ 0) :
    M * s' * M⁻¹ = TauCeti.diagGL ![Units.mk0 (s'.val 1 1) hb, Units.mk0 (s'.val 0 0) ha] := by
  rw [mul_inv_eq_iff_eq_mul]; refine Units.ext (Matrix.ext fun i j ↦ ?_); rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [hM00, hM11, hs01, hs10, mul_comm]

private lemma mem_compactModCenter_of_diag_val_eq_one {w : New.FinPlace L} {γ_w y : GL (Fin 2) (New.LocField w)} {u₁ u₂ : (New.LocField w)ˣ}
    (hy : y⁻¹ * γ_w * y = TauCeti.diagGL ![u₁, u₂]) (hne : u₁ ≠ u₂) {s : locCentralizer γ_w} (hv : Valued.v ((y⁻¹ * s.val * y).val 0 0 / (y⁻¹ * s.val * y).val 1 1) = 1) : s.val ∈ locCompactModCenter γ_w := by
  obtain ⟨h01, h10, hdet⟩ := diag_of_conj_cent hy hne s; set s' := y⁻¹ * s.val * y
  let a := Units.mk0 (s'.val 0 0) (left_ne_zero_of_mul hdet); let b := Units.mk0 (s'.val 1 1) (right_ne_zero_of_mul hdet)
  have hs'_eq : s' = Matrix.GeneralLinearGroup.scalar (Fin 2) b * TauCeti.diagGL ![a * b⁻¹, 1] := by refine Units.ext (Matrix.ext fun i j ↦ ?_); fin_cases i <;> fin_cases j <;> simp [a, b, h01, h10, TauCeti.diagGL_coe]; field_simp [right_ne_zero_of_mul hdet]
  set t := y * TauCeti.diagGL ![a * b⁻¹, 1] * y⁻¹
  have ht_cent : t ∈ locCentralizer γ_w := by
    change t⁻¹ * γ_w * t = γ_w; have hdiag : TauCeti.diagGL ![a * b⁻¹, 1] ∈ locCentralizer (TauCeti.diagGL ![u₁, u₂]) := (by rw [mem_locCentralizer_diagGL_iff hne]; simp)
    have hy' : γ_w = y * TauCeti.diagGL ![u₁, u₂] * y⁻¹ := (by rw [← hy]; group); calc t⁻¹ * γ_w * t = y * ((TauCeti.diagGL ![a * b⁻¹, 1])⁻¹ * TauCeti.diagGL ![u₁, u₂] * TauCeti.diagGL ![a * b⁻¹, 1]) * y⁻¹ := by rw [hy']; simp only [t]; group
      _ = γ_w := by rw [hdiag]; exact hy'.symm
  have hab_v : Valued.v (a * b⁻¹).val = 1 := (by simpa [a, b, div_eq_mul_inv] using hv)
  have ht_tr : Valued.v t.val.trace ≤ 1 := (by rw [show t.val.trace = (a * b⁻¹).val + 1 by simpa [t, Matrix.trace_fin_two] using trace_conj_gl' y⁻¹ (TauCeti.diagGL ![a * b⁻¹, 1])]; exact (Valuation.map_add _ _ _).trans (max_le hab_v.le (by simp)))
  have ht_det : Valued.v t.val.det = 1 := (by rw [show t.val.det = (a * b⁻¹).val by simpa [t, Matrix.det_fin_two] using det_conj_gl' y⁻¹ (TauCeti.diagGL ![a * b⁻¹, 1])]; exact hab_v)
  rw [show s.val = Matrix.GeneralLinearGroup.scalar (Fin 2) b * t by rw [show s.val = y * s' * y⁻¹ by simp only [s']; group, hs'_eq, ← mul_assoc y, ← Matrix.GeneralLinearGroup.scalar_commute b y, mul_assoc, mul_assoc, ← mul_assoc y]]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (scalar_mem_locCenter_inf γ_w b)) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨ht_cent, ht_tr, ht_det⟩))

private lemma elliptic_finite_index_compactModCenter {w : New.FinPlace L} (γ_w : GL (Fin 2) (New.LocField w)) (hreg : γ_w.val.trace ^ 2 ≠ 4 * γ_w.val.det) (hellip : ∀ μ : New.LocField w, μ ^ 2 - γ_w.val.trace * μ + γ_w.val.det ≠ 0) :
    Finite (locCentralizer γ_w ⧸ (locCompactModCenter γ_w).subgroupOf (locCentralizer γ_w)) := by
  let φ : locCentralizer γ_w →* Multiplicative (ZMod 2) :=
    { toFun := fun t ↦ Multiplicative.ofAdd (vExp t.val.det.ne_zero : ZMod 2),
      map_one' := by simp only [OneMemClass.coe_one, map_one]; have h : vExp (w := w) one_ne_zero = 0 := WithZero.exp_inj.mp (by rw [← vExp_spec, map_one, WithZero.exp_zero]); simp [h],
      map_mul' := fun a b ↦ by simp only [← ofAdd_add]; congr 1; have h : WithZero.exp (vExp (a * b).val.det.ne_zero) = WithZero.exp (vExp a.val.det.ne_zero + vExp b.val.det.ne_zero) := (by rw [WithZero.exp_add, ← vExp_spec, ← vExp_spec, ← vExp_spec, Subgroup.coe_mul, map_mul, Units.val_mul, Valuation.map_mul]); rw [WithZero.exp_inj.mp h, Int.cast_add] }
  have hker : φ.ker ≤ (locCompactModCenter γ_w).subgroupOf (locCentralizer γ_w) := by
    intro t ht; obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (vExp t.val.det.ne_zero) 2).mp (by simpa [φ] using ht)
    let z : (New.LocField w)ˣ := New.uniformizer w ^ m; let t' := Matrix.GeneralLinearGroup.scalar (Fin 2) z * t.val
    have hz_val : Valued.v z.val = WithZero.exp (-m) := (by simp [z, Units.val_zpow_eq_zpow_val, New.v_uniformizer, ← WithZero.exp_zsmul]); have ht'_cent : t' ∈ locCentralizer γ_w := mul_mem (scalar_mem_locCenter_inf γ_w z).2 t.prop
    have ht'_det : Valued.v t'.val.det = 1 := (by rw [show t'.val.det = z.val ^ 2 * (Matrix.GeneralLinearGroup.det t.val).val by simp [t', Units.val_mul, Matrix.det_fin_two, sq], Valuation.map_mul, map_pow, hz_val, vExp_spec t.val.det.ne_zero, hm, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero]; congr 1; simp)
    have ht'_mem : t' ∈ locCompactModCenter γ_w := by
      by_cases hsc : ∃ c : New.LocField w, t'.val = c • 1
      · obtain ⟨c, hc⟩ := hsc; have hc_ne : c ≠ 0 := fun h0 ↦ t'.det.ne_zero (by simp [hc, h0]); exact Subgroup.mem_sup_left ⟨⟨Units.mk0 c hc_ne, Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hc])⟩, ht'_cent⟩
      · have ht'_comm : t'.val * γ_w.val = γ_w.val * t'.val := (by simpa [Units.val_mul] using (congrArg Units.val (show γ_w * t' = t' * γ_w by rw [show γ_w * t' = t' * (t'⁻¹ * γ_w * t') by group, show t'⁻¹ * γ_w * t' = γ_w from ht'_cent])).symm)
        obtain ⟨c, r, hcr⟩ := (regular_centralizer_eq_span γ_w hreg t'.val).mp ht'_comm; have hr_ne : r ≠ 0 := fun hr0 ↦ hsc ⟨c, by rw [hcr, hr0, zero_smul, add_zero]⟩
        refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨ht'_cent, elliptic_v_trace_le_one t' ht'_det fun μ hμ ↦ ?_, ht'_det⟩)
        have h0 : ((c - μ) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r • γ_w.val).det = 0 := (by rw [sub_smul, sub_add_eq_add_sub, ← hcr, show (t'.val - μ • 1).det = μ ^ 2 - t'.val.trace * μ + t'.val.det by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring]; exact hμ)
        rw [show ((c - μ) • 1 + r • γ_w.val).det = r ^ 2 * (((μ - c) / r) ^ 2 - γ_w.val.trace * ((μ - c) / r) + γ_w.val.det) by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; field_simp [hr_ne]; ring] at h0
        exact hellip ((μ - c) / r) ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hr_ne))
    change t.val ∈ locCompactModCenter γ_w; rw [show t.val = (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * t' by simp [t']]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left (scalar_mem_locCenter_inf γ_w z))) ht'_mem
  have : Finite (locCentralizer γ_w ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.quotientKerEquivRange φ).toEquiv.injective
  exact Finite.of_surjective (Quotient.lift (fun x ↦ QuotientGroup.mk x) fun _ _ hab ↦ QuotientGroup.eq.mpr (hker (QuotientGroup.leftRel_apply.mp hab))) fun y ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨QuotientGroup.mk x, rfl⟩

private lemma split_antidiag_finite {w : New.FinPlace L} (σ_loc : New.LocField w →+* New.LocField w)
    (hσ_val : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z) {γ_w δ y : GL (Fin 2) (New.LocField w)} {u₁ u₂ : (New.LocField w)ˣ}
    (hy : y⁻¹ * γ_w * y = TauCeti.diagGL ![u₁, u₂]) (hne : u₁ ≠ u₂) {S_a' : Subgroup (locCentralizer γ_w)}
    (hfin_S : Finite ((locCompactModCenter γ_w).subgroupOf (locCentralizer γ_w) ⧸ S_a'.subgroupOf ((locCompactModCenter γ_w).subgroupOf (locCentralizer γ_w))))
    {C₂ : Set (GL (Fin 2) (New.LocField w))} (hC₂ : IsCompact C₂)
    (hM00 : (y⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc y).val 0 0 = 0) (hM11 : (y⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc y).val 1 1 = 0) :
    let H_ord := locCentralizer γ_w; let θ (s : GL (Fin 2) (New.LocField w)) := δ * Matrix.GeneralLinearGroup.map σ_loc s * δ⁻¹
    let E : Set H_ord := {s | ∃ z : (New.LocField w)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (s.val⁻¹ * θ s.val) ∈ C₂}
    ((QuotientGroup.mk : H_ord → H_ord ⧸ ((locTwistedCentralizer σ_loc δ).subgroupOf H_ord ⊔ S_a')) '' E).Finite := by
  classical
  intro H_ord θ E; let M := y⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc y; let T₀' := (locCompactModCenter γ_w).subgroupOf H_ord
  let expOf (s : H_ord) : ℤ := let h := diag_of_conj_cent hy hne s; vExp (div_ne_zero (left_ne_zero_of_mul h.2.2) (right_ne_zero_of_mul h.2.2))
  let C₄ : Set (GL (Fin 2) (New.LocField w)) := ((fun g ↦ y⁻¹ * g * y) '' C₂) ∩ {g | g.val 0 1 = 0 ∧ g.val 1 0 = 0}
  have hC₄ : IsCompact C₄ := (hC₂.image ((continuous_const.mul continuous_id).mul continuous_const)).inter_right ((isClosed_eq (continuous_gl_entry 0 1) continuous_const).inter (isClosed_eq (continuous_gl_entry 1 0) continuous_const))
  have hC₄_nz : ∀ g ∈ C₄, g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := fun g ⟨_, hg⟩ ↦ by have hd : g.val 0 0 * g.val 1 1 ≠ 0 := (by rw [← show g.val.det = g.val 0 0 * g.val 1 1 by simp [Matrix.det_fin_two, hg.1, hg.2]]; exact g.det.ne_zero); exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  let f₁ : GL (Fin 2) (New.LocField w) → ℝ := fun g ↦ ‖g.val 0 0‖ / ‖g.val 1 1‖; let f₂ : GL (Fin 2) (New.LocField w) → ℝ := fun g ↦ ‖g.val 1 1‖ / ‖g.val 0 0‖
  obtain ⟨R₁, hR₁⟩ := (hC₄.image_of_continuousOn ((continuous_gl_entry 0 0).norm.continuousOn.div (continuous_gl_entry 1 1).norm.continuousOn fun g hg ↦ norm_ne_zero_iff.mpr (hC₄_nz g hg).2)).bddAbove
  obtain ⟨R₂, hR₂⟩ := (hC₄.image_of_continuousOn ((continuous_gl_entry 1 1).norm.continuousOn.div (continuous_gl_entry 0 0).norm.continuousOn fun g hg ↦ norm_ne_zero_iff.mpr (hC₄_nz g hg).1)).bddAbove
  set N₁ := Nat.ceil R₁ + 1; set N₂ := Nat.ceil R₂ + 1
  have hE_bd : ∀ s ∈ E, expOf s ∈ Finset.Icc (-(N₁ : ℤ)) (N₂ : ℤ) := by
    rintro s ⟨z, hz⟩; obtain ⟨hs01, hs10, hs_det⟩ := diag_of_conj_cent hy hne s; set s' := y⁻¹ * s.val * y; set a := s'.val 0 0; set b := s'.val 1 1
    have ha_ne := left_ne_zero_of_mul hs_det; have hb_ne := right_ne_zero_of_mul hs_det; have ha' := (map_ne_zero σ_loc).mpr ha_ne; have hb' := (map_ne_zero σ_loc).mpr hb_ne
    let u₀ := z⁻¹ * Units.mk0 a⁻¹ (inv_ne_zero ha_ne) * Units.mk0 (σ_loc b) hb'; let u₁ := z⁻¹ * Units.mk0 b⁻¹ (inv_ne_zero hb_ne) * Units.mk0 (σ_loc a) ha'
    let c := y⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (s.val⁻¹ * θ s.val)) * y
    have hc_diag : c = TauCeti.diagGL ![u₀, u₁] := by
      have hc_eq : c = (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (s'⁻¹ * TauCeti.diagGL ![Units.mk0 (σ_loc b) hb', Units.mk0 (σ_loc a) ha']) := by
        have hd' := antidiag_conj_diag M (Matrix.GeneralLinearGroup.map σ_loc s') hM00 hM11 (by simp [hs01]) (by simp [hs10]) ha' hb'; simp only [Matrix.GeneralLinearGroup.map_apply] at hd'; rw [← hd']
        have hc1 : c = (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (y⁻¹ * (s.val⁻¹ * θ s.val) * y) := (by dsimp only [c]; rw [← map_inv, ← mul_assoc y⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute z⁻¹ y⁻¹]; simp [mul_assoc])
        rw [hc1]; congr 1; simp only [θ, s', M, map_mul, map_inv]; group
      have hs_eq : s' * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * TauCeti.diagGL ![u₀, u₁]) = TauCeti.diagGL ![Units.mk0 (σ_loc b) hb', Units.mk0 (σ_loc a) ha'] := by
        refine Units.ext (Matrix.ext fun i j ↦ ?_); rw [Units.val_mul s', Units.val_mul (Matrix.GeneralLinearGroup.scalar (Fin 2) z)]; simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [u₀, u₁, hs01, hs10, a, b, Units.val_inv_eq_inv_val]
        · simp only [mul_assoc]; rw [mul_inv_cancel_left₀ z.ne_zero, mul_inv_cancel_left₀ ha_ne]
        · simp only [mul_assoc]; rw [mul_inv_cancel_left₀ z.ne_zero, mul_inv_cancel_left₀ hb_ne]
      rw [hc_eq, ← hs_eq, ← mul_assoc s'⁻¹, inv_mul_cancel, one_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    have hc_C₄ : c ∈ C₄ := ⟨⟨_, hz, rfl⟩, by simp [hc_diag]⟩; have hσ_norm (x : New.LocField w) : ‖σ_loc x‖ = ‖x‖ := (by rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def, hσ_val])
    have hf₁_eq : f₁ c = (‖b‖ / ‖a‖) ^ 2 := (by simp only [f₁, hc_diag, TauCeti.diagGL_coe, u₀, u₁, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv, hσ_norm]; have := norm_ne_zero_iff.mpr z.ne_zero; have := norm_ne_zero_iff.mpr ha_ne; have := norm_ne_zero_iff.mpr hb_ne; field_simp)
    have hf₂_eq : f₂ c = (‖a‖ / ‖b‖) ^ 2 := (by simp only [f₂, hc_diag, TauCeti.diagGL_coe, u₀, u₁, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv, hσ_norm]; have := norm_ne_zero_iff.mpr z.ne_zero; have := norm_ne_zero_iff.mpr ha_ne; have := norm_ne_zero_iff.mpr hb_ne; field_simp)
    have hq_ne : (w.q : NNReal) ≠ 0 := (by exact_mod_cast w.q_ne_zero); have hq_ge2 : (2 : ℝ) ≤ (w.q : ℝ) := (by exact_mod_cast w.one_lt_q)
    have hnorm_ab : ‖a‖ / ‖b‖ = (w.q : ℝ) ^ (expOf s) := by rw [← norm_div, NumberField.FinitePlace.norm_def, vExp_spec (div_ne_zero ha_ne hb_ne), show WithZero.exp (expOf s) = (WithZero.exp (-1 : ℤ)) ^ (-expOf s) by rw [← WithZero.exp_zsmul, zsmul_eq_mul]; simp, map_zpow₀, WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp), NNReal.coe_zpow]; simp
    have hbd_nat (k : ℤ) (hk : 0 ≤ k) {R : ℝ} (hle : ((w.q : ℝ) ^ k) ^ 2 ≤ R) : k ≤ (Nat.ceil R + 1 : ℤ) := by
      set n := k.toNat; have hn : (n : ℤ) = k := Int.toNat_of_nonneg hk; have h1 : (1 : ℝ) ≤ (w.q : ℝ) ^ n := one_le_pow₀ (by linarith); have h2 : (n : ℝ) < (2 : ℝ) ^ n := (by exact_mod_cast Nat.lt_two_pow_self); have h3 : (2 : ℝ) ^ n ≤ (w.q : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq_ge2 n; have h4 : (w.q : ℝ) ^ n ≤ ((w.q : ℝ) ^ n) ^ 2 := (by nlinarith); have h5 : ((w.q : ℝ) ^ n) ^ 2 ≤ R := (by simpa [← hn, zpow_natCast] using hle); have hlt_nat : n < Nat.ceil R + 1 := (by exact_mod_cast (by linarith [Nat.le_ceil R] : (n : ℝ) < (Nat.ceil R : ℝ) + 1)); omega
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_cases hneg : expOf s ≤ 0
      · have h1 : f₁ c ≤ R₁ := hR₁ ⟨c, hc_C₄, rfl⟩; rw [hf₁_eq, show ‖b‖ / ‖a‖ = (w.q : ℝ) ^ (-expOf s) by rw [← one_div_div, one_div, hnorm_ab, zpow_neg]] at h1; have := hbd_nat (-expOf s) (by omega) h1; omega
      · omega
    · by_cases hpos : 0 ≤ expOf s
      · have h1 : f₂ c ≤ R₂ := hR₂ ⟨c, hc_C₄, rfl⟩; rw [hf₂_eq, hnorm_ab] at h1; exact hbd_nat (expOf s) hpos h1
      · omega
  let q₁ : H_ord → H_ord ⧸ T₀' := QuotientGroup.mk
  have hq₁_fin : (q₁ '' E).Finite := by
    have hinj : ∀ s₁ ∈ E, ∀ s₂ ∈ E, expOf s₁ = expOf s₂ → q₁ s₁ = q₁ s₂ := by
      intro s₁ _ s₂ _ h12; refine QuotientGroup.eq.mpr ?_; change (s₁⁻¹ * s₂).val ∈ locCompactModCenter γ_w; refine mem_compactModCenter_of_diag_val_eq_one hy hne (s := s₁⁻¹ * s₂) ?_; obtain ⟨h01, h10, hdet1⟩ := diag_of_conj_cent hy hne s₁
      rw [show y⁻¹ * (s₁⁻¹ * s₂).val * y = (y⁻¹ * s₁.val * y)⁻¹ * (y⁻¹ * s₂.val * y) by rw [Subgroup.coe_mul, Subgroup.coe_inv]; group, Units.val_mul, inv_val_diag (y⁻¹ * s₁.val * y) h01 h10 (left_ne_zero_of_mul hdet1) (right_ne_zero_of_mul hdet1)]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
      have hd₁ := diag_of_conj_cent hy hne s₁; have hd₂ := diag_of_conj_cent hy hne s₂
      rw [show ((y⁻¹ * s₁.val * y).val 0 0)⁻¹ * (y⁻¹ * s₂.val * y).val 0 0 / (((y⁻¹ * s₁.val * y).val 1 1)⁻¹ * (y⁻¹ * s₂.val * y).val 1 1) = ((y⁻¹ * s₁.val * y).val 0 0 / (y⁻¹ * s₁.val * y).val 1 1)⁻¹ * ((y⁻¹ * s₂.val * y).val 0 0 / (y⁻¹ * s₂.val * y).val 1 1) by ring, Valuation.map_mul, map_inv₀, vExp_spec (div_ne_zero (left_ne_zero_of_mul hd₁.2.2) (right_ne_zero_of_mul hd₁.2.2)), vExp_spec (div_ne_zero (left_ne_zero_of_mul hd₂.2.2) (right_ne_zero_of_mul hd₂.2.2))]
      change (WithZero.exp (expOf s₁))⁻¹ * WithZero.exp (expOf s₂) = 1; rw [h12, inv_mul_cancel₀ WithZero.exp_ne_zero]
    exact ((Finset.finite_toSet (Finset.Icc (-(N₁ : ℤ)) (N₂ : ℤ))).image (fun k : ℤ ↦ if hk : ∃ s ∈ E, expOf s = k then q₁ hk.choose else QuotientGroup.mk 1)).subset (by rintro _ ⟨s, hs, rfl⟩; refine ⟨expOf s, hE_bd s hs, ?_⟩; have hex : ∃ s' ∈ E, expOf s' = expOf s := ⟨s, hs, rfl⟩; simp only [hex, ↓reduceDIte]; exact hinj _ hex.choose_spec.1 s hs hex.choose_spec.2)
  exact finite_image_quot_of_cosets hfin_S hq₁_fin

end BaseLemmas

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma locMap_sigma_comp_incl {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    (New.locMap σ.toRingHom hw_fix).comp (New.locMap (algebraMap F L) hw) = New.locMap (algebraMap F L) hw :=
  RingHom.ext fun z ↦ (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F u).eq (fun x ↦ by simp [σ.commutes]) ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw)) (New.continuous_locMap _ hw) z

private lemma split_diag_finite {u : New.FinPlace F} {w : New.FinPlace L} {p : ℕ} (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    {γ_w δ y : GL (Fin 2) (New.LocField w)} (hγ_w : γ_w = locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ) {u₁ u₂ : (New.LocField w)ˣ} (hy : y⁻¹ * γ_w * y = TauCeti.diagGL ![u₁, u₂]) (hne : u₁ ≠ u₂)
    (hcomm_H : ∀ a b : locCentralizer γ_w, a * b = b * a) {S_a' : Subgroup (locCentralizer γ_w)} (hfin_S : Finite ((locCompactModCenter γ_w).subgroupOf (locCentralizer γ_w) ⧸ S_a'.subgroupOf ((locCompactModCenter γ_w).subgroupOf (locCentralizer γ_w))))
    (hM01 : (y⁻¹ * δ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) y).val 0 1 = 0) (hM10 : (y⁻¹ * δ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) y).val 1 0 = 0) :
    Finite (locCentralizer γ_w ⧸ ((locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ).subgroupOf (locCentralizer γ_w) ⊔ S_a')) := by
  let σ_loc := New.locMap σ.toRingHom hw_fix; let H_ord := locCentralizer γ_w; obtain ⟨ϖ₀, hϖ₀_fix, hϖ₀_lt⟩ := exists_sigma_fixed_valued_lt_one hw σ hw_fix
  set k₀ := vExp ϖ₀.ne_zero; have hk₀_neg : k₀ < 0 := WithZero.exp_lt_exp.mp (by rw [← vExp_spec, WithZero.exp_zero]; exact hϖ₀_lt)
  set e : ℕ := (-k₀).toNat; have he_pos : 0 < e := (by omega); have : NeZero e := ⟨he_pos.ne'⟩; have he_eq : (e : ℤ) = -k₀ := Int.toNat_of_nonneg (by omega)
  let expOf (s : H_ord) : ℤ := let h := diag_of_conj_cent hy hne s; vExp (div_ne_zero (left_ne_zero_of_mul h.2.2) (right_ne_zero_of_mul h.2.2))
  let ψ : H_ord →* Multiplicative (ZMod e) :=
    { toFun := fun s ↦ Multiplicative.ofAdd (expOf s : ZMod e),
      map_one' := by change Multiplicative.ofAdd (expOf 1 : ZMod e) = 1; have hd1 := diag_of_conj_cent hy hne (1 : H_ord); have h : WithZero.exp (expOf (1 : H_ord)) = WithZero.exp 0 := (by rw [← vExp_spec (div_ne_zero (left_ne_zero_of_mul hd1.2.2) (right_ne_zero_of_mul hd1.2.2))]; simp); rw [WithZero.exp_inj.mp h, Int.cast_zero, ofAdd_zero],
      map_mul' := fun s₁ s₂ ↦ by simp only [← ofAdd_add]; congr 1; have hd₁ := diag_of_conj_cent hy hne s₁; have hmul : y⁻¹ * (s₁ * s₂).val * y = (y⁻¹ * s₁.val * y) * (y⁻¹ * s₂.val * y) := (by rw [Subgroup.coe_mul]; group); have h : WithZero.exp (expOf (s₁ * s₂)) = WithZero.exp (expOf s₁ + expOf s₂) := (by dsimp only [expOf]; rw [WithZero.exp_add, ← vExp_spec, ← vExp_spec, ← vExp_spec, hmul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp only [hd₁.1, hd₁.2.1, zero_mul, add_zero, zero_add]; rw [← div_mul_div_comm, Valuation.map_mul]); rw [WithZero.exp_inj.mp h, Int.cast_add] }
  have hker : ψ.ker ≤ (locTwistedCentralizer σ_loc δ).subgroupOf H_ord ⊔ (locCompactModCenter γ_w).subgroupOf H_ord := by
    intro s hs; obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (expOf s) e).mp (by simpa [ψ] using hs)
    let h' := TauCeti.diagGL ![ϖ₀ ^ q, 1]; obtain ⟨h, hh_eq⟩ : ∃ h : GL (Fin 2) (New.LocField w), h = y * h' * y⁻¹ := ⟨_, rfl⟩
    have hh_tw : h ∈ locTwistedCentralizer σ_loc δ := by
      change h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h = δ; have hpow : σ_loc ϖ₀.val ^ q = ϖ₀.val ^ q := congrArg (· ^ q) hϖ₀_fix
      have hmap_h' : Matrix.GeneralLinearGroup.map σ_loc h' = h' := Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h']; exact hpow)
      have hM_comm := diagGL_comm_diag (y⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc y) h' hM01 hM10 (by simp [h']) (by simp [h'])
      calc h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h = y * (h'⁻¹ * (y⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc y) * Matrix.GeneralLinearGroup.map σ_loc h') * (Matrix.GeneralLinearGroup.map σ_loc y)⁻¹ := by rw [hh_eq]; simp only [map_mul, map_inv]; group
        _ = δ := by rw [hmap_h', hM_comm]; group
    have hh_ord : h ∈ H_ord := by change h⁻¹ * γ_w * h = γ_w; have hN := locTwistedNorm_twisted_conj σ hσ_ord hw_fix δ h; change h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h = δ at hh_tw; rw [hh_tw, ← hγ_w] at hN; exact hN.symm
    let hs' : H_ord := ⟨h, hh_ord⟩ * s
    have hhs_mem : hs' ∈ (locCompactModCenter γ_w).subgroupOf H_ord := by
      refine mem_compactModCenter_of_diag_val_eq_one hy hne (s := hs') ?_; have hconj : y⁻¹ * hs'.val * y = h' * (y⁻¹ * s.val * y) := (by rw [Subgroup.coe_mul]; change y⁻¹ * (h * s.val) * y = _; rw [hh_eq]; group)
      have h00 : (h' * (y⁻¹ * s.val * y)).val 0 0 = (ϖ₀ ^ q).val * (y⁻¹ * s.val * y).val 0 0 := (by dsimp only [h']; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp)
      have h11 : (h' * (y⁻¹ * s.val * y)).val 1 1 = (y⁻¹ * s.val * y).val 1 1 := (by dsimp only [h']; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp); have hd_s := diag_of_conj_cent hy hne s
      rw [hconj, h00, h11, mul_div_assoc, Valuation.map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, vExp_spec ϖ₀.ne_zero, vExp_spec (div_ne_zero (left_ne_zero_of_mul hd_s.2.2) (right_ne_zero_of_mul hd_s.2.2)), ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
      congr 1; simp only [smul_eq_mul]; change q * k₀ + expOf s = 0; rw [hq, he_eq]; ring
    rw [show s = (⟨h, hh_ord⟩ : H_ord)⁻¹ * hs' by simp [hs']]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left hh_tw)) (Subgroup.mem_sup_right hhs_mem)
  have : Finite (H_ord ⧸ ψ.ker) := Finite.of_injective _ (QuotientGroup.quotientKerEquivRange ψ).toEquiv.injective
  exact finite_quot_of_sup_T0 hcomm_H hfin_S (Finite.of_surjective (Quotient.lift (fun x ↦ QuotientGroup.mk x) fun _ _ hab ↦ QuotientGroup.eq.mpr (hker (QuotientGroup.leftRel_apply.mp hab))) fun z ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z; exact ⟨QuotientGroup.mk x, rfl⟩)

/-- Support-finiteness half of `localTwistedOrbitalSum_support_finite_and_commensurable`. -/
theorem localSupportAux_localTwisted_support_finite {u : New.FinPlace F}
    {w : New.FinPlace L} (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField w)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField w))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField w))))
    (g₀ : GL (Fin 2) (New.LocField w)) :
    let G := GL (Fin 2) (New.LocField w)
    let σ_loc := New.locMap σ.toRingHom hw_fix
    {x : DoubleCoset.Quotient (locTwistedCentralizer σ_loc δ : Set G)
        ((locCenter w ⊔ K : Subgroup G) : Set G) |
      ∃ z : (New.LocField w)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (x.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc x.out) ∈
          (K : Set G) * {g₀} * (K : Set G)}.Finite := by
  intro G σ_loc; have _ := hp; have _ := hdeg
  set ι := New.locMap (algebraMap F L) hw; set γ_w := locTwistedNorm σ_loc p δ; set H_tw := locTwistedCentralizer σ_loc δ; set H_ord := locCentralizer γ_w; set ZK := locCenter w ⊔ K; set C₁ : Set G := (K : Set G) * {g₀} * (K : Set G)
  have htr_eq : γ_w.val.trace = ι γ.val.trace := (by obtain ⟨h, hh⟩ := hnorm; rw [← trace_conj_gl' h γ_w, hh]; simp [ι, Matrix.trace_fin_two, map_add])
  have hdet_eq : γ_w.val.det = ι γ.val.det := (by obtain ⟨h, hh⟩ := hnorm; rw [← det_conj_gl' h γ_w, hh]; simp [ι, Matrix.det_fin_two, map_sub, map_mul])
  have hreg_w : γ_w.val.trace ^ 2 ≠ 4 * γ_w.val.det := fun heq ↦ hreg <| ι.injective <| by rw [htr_eq, hdet_eq] at heq; simpa [map_pow, map_mul, map_ofNat] using heq
  have hH_le : H_tw ≤ H_ord := fun s hs ↦ by change s⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc s = δ at hs; have hN := locTwistedNorm_twisted_conj σ hσ_ord hw_fix δ s; rw [hs] at hN; exact hN.symm
  have hC₁ : IsCompact C₁ := (hK_comp.mul isCompact_singleton).mul hK_comp
  obtain ⟨F_g, -, hF_fin, hF_cov⟩ := (hC₁.image (continuous_locTwistedNorm σ_loc (New.continuous_locMap _ hw_fix) p)).elim_finite_subcover_image (fun g _ ↦ isOpen_doubleCoset_mul K hK_open g) fun g hg ↦ Set.mem_iUnion₂.mpr ⟨g, hg, ⟨g, ⟨1, K.one_mem, g, rfl, one_mul g⟩, 1, K.one_mem, mul_one g⟩⟩
  let π : DoubleCoset.Quotient (H_tw : Set G) (ZK : Set G) → DoubleCoset.Quotient (H_ord : Set G) (ZK : Set G) :=
    Quotient.lift (fun x ↦ DoubleCoset.mk H_ord ZK x) fun a b hab ↦ by
      change DoubleCoset.doubleCoset a (H_tw : Set G) (ZK : Set G) = DoubleCoset.doubleCoset b (H_tw : Set G) (ZK : Set G) at hab
      obtain ⟨h, hh, k, hk, h_ab⟩ := DoubleCoset.mem_doubleCoset.mp (hab ▸ DoubleCoset.mem_doubleCoset_self _ _ _); exact (DoubleCoset.eq.mpr ⟨h, hH_le hh, k, hk, h_ab⟩).symm
  let S_tw : Set (DoubleCoset.Quotient (H_tw : Set G) (ZK : Set G)) := {x | ∃ z : (New.LocField w)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc x.out) ∈ C₁}
  have hπ_fin : (π '' S_tw).Finite := by
    have hsub : π '' S_tw ⊆ ⋃ g ∈ F_g, {y : DoubleCoset.Quotient (H_ord : Set G) (ZK : Set G) | ∃ z : (New.LocField w)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (y.out⁻¹ * γ_w * y.out) ∈ (K : Set G) * {g} * (K : Set G)} := by
      rintro _ ⟨q, ⟨z, hz⟩, rfl⟩; set x := q.out; set y := π q
      have hπq : DoubleCoset.mk H_ord ZK x = DoubleCoset.mk H_ord ZK y.out := (show DoubleCoset.mk H_ord ZK x = π q from by simpa [π, x] using congrArg π (Quotient.out_eq q)).trans (Quotient.out_eq y).symm
      obtain ⟨h, hh, k, hk, hy_out⟩ := DoubleCoset.eq.mp hπq; obtain ⟨z₁, k', hk', rfl⟩ := mem_locCenter_sup_iff.mp hk; set c₁ := (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc x)
      obtain ⟨g, hg_F, hg_cov⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨c₁, hz, rfl⟩); refine Set.mem_iUnion₂.mpr ⟨g, hg_F, ?_⟩; set Nz := ∏ i ∈ Finset.range p, Units.map (σ_loc ^ i).toMonoidHom z
      have hx_norm : x⁻¹ * γ_w * x = Matrix.GeneralLinearGroup.scalar (Fin 2) Nz * locTwistedNorm σ_loc p c₁ := by have h2 := congrArg (locTwistedNorm σ_loc p) (show x⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc x = Matrix.GeneralLinearGroup.scalar (Fin 2) z * c₁ by simp [c₁]); rwa [locTwistedNorm_twisted_conj σ hσ_ord hw_fix δ x, locTwistedNorm_scalar_mul] at h2
      have hconj : y.out⁻¹ * γ_w * y.out = Matrix.GeneralLinearGroup.scalar (Fin 2) Nz * (k'⁻¹ * locTwistedNorm σ_loc p c₁ * k') := by
        have hh_cent : h⁻¹ * γ_w * h = γ_w := hh; rw [hy_out]
        calc (h * x * (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁ * k'))⁻¹ * γ_w * (h * x * (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁ * k')) = k'⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z₁)⁻¹ * (x⁻¹ * (h⁻¹ * γ_w * h) * x) * Matrix.GeneralLinearGroup.scalar (Fin 2) z₁) * k' := by group
          _ = k'⁻¹ * (x⁻¹ * γ_w * x) * k' := by rw [hh_cent, conj_scalar_cancel]
          _ = _ := by rw [hx_norm, ← mul_assoc k'⁻¹, ← Matrix.GeneralLinearGroup.scalar_commute Nz k'⁻¹]; simp only [mul_assoc]
      refine ⟨Nz, ?_⟩; rw [hconj, ← mul_assoc, inv_mul_cancel, one_mul]; obtain ⟨_, ⟨a, ha, x₀, hx₀, rfl⟩, b, hb, hc_eq⟩ := hg_cov; rw [Set.mem_singleton_iff] at hx₀; rw [hx₀] at hc_eq
      refine ⟨k'⁻¹ * a * g, ⟨k'⁻¹ * a, K.mul_mem (K.inv_mem hk') ha, g, rfl, rfl⟩, b * k', K.mul_mem hb hk', by rw [← hc_eq]; group⟩
    exact (hF_fin.biUnion fun g _ ↦ localSupportAux_orbital_support_finite γ_w hreg_w K hK_open hK_comp g).subset hsub
  have hfib_fin : ∀ y ∈ π '' S_tw, (S_tw ∩ π ⁻¹' {y}).Finite := by
    intro y _; set a₀ := y.out
    let C₂ : Set G := {a₀} * ((K : Set G) * C₁ * ((Matrix.GeneralLinearGroup.map σ_loc) '' (K : Set G))⁻¹) * {(δ * Matrix.GeneralLinearGroup.map σ_loc a₀)⁻¹}
    have hC₂ : IsCompact C₂ := (isCompact_singleton.mul ((hK_comp.mul hC₁).mul (hK_comp.image (continuous_gl_map σ_loc (New.continuous_locMap _ hw_fix))).inv)).mul isCompact_singleton
    let θ (s : G) := δ * Matrix.GeneralLinearGroup.map σ_loc s * δ⁻¹; let E : Set H_ord := {s | ∃ z : (New.LocField w)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (s.val⁻¹ * θ s.val) ∈ C₂}
    let H_tw' := H_tw.subgroupOf H_ord; let S_a' := (H_ord ⊓ (ConjAct.toConjAct a₀ • ZK)).subgroupOf H_ord; let q₂ : H_ord → H_ord ⧸ (H_tw' ⊔ S_a') := QuotientGroup.mk
    have hE_fin : (q₂ '' E).Finite := by
      have hrel := (localSupportAux_commensurable γ_w hreg_w K hK_open hK_comp a₀).2
      have hT₀_le : locCompactModCenter γ_w ≤ H_ord := sup_le inf_le_right fun t ht ↦ Subgroup.closure_induction (fun _ h ↦ h.1) H_ord.one_mem (fun _ _ _ _ ↦ H_ord.mul_mem) (fun _ _ ↦ H_ord.inv_mem) ht
      have hfin_T₀ : Finite (locCompactModCenter γ_w ⧸ (H_ord ⊓ (ConjAct.toConjAct a₀ • ZK)).subgroupOf (locCompactModCenter γ_w)) := Nat.finite_of_card_ne_zero hrel.ne'
      have hfin_S : Finite ((locCompactModCenter γ_w).subgroupOf H_ord ⧸ S_a'.subgroupOf ((locCompactModCenter γ_w).subgroupOf H_ord)) :=
        Finite.of_surjective (Quotient.lift (fun t : locCompactModCenter γ_w ↦ QuotientGroup.mk (s := S_a'.subgroupOf ((locCompactModCenter γ_w).subgroupOf H_ord)) (⟨⟨t.1, hT₀_le t.2⟩, t.2⟩ : (locCompactModCenter γ_w).subgroupOf H_ord))
          fun (t₁ t₂ : locCompactModCenter γ_w) (hab : QuotientGroup.leftRel ((H_ord ⊓ (ConjAct.toConjAct a₀ • ZK)).subgroupOf (locCompactModCenter γ_w)) t₁ t₂) ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := (H_ord ⊓ (ConjAct.toConjAct a₀ • ZK)).subgroupOf (locCompactModCenter γ_w))).mp hab))
          fun z ↦ by obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective z; exact ⟨QuotientGroup.mk (s := (H_ord ⊓ (ConjAct.toConjAct a₀ • ZK)).subgroupOf (locCompactModCenter γ_w)) ⟨t.1.1, t.2⟩, rfl⟩
      by_cases hsplit : ∃ μ₁ : New.LocField w, μ₁ ^ 2 - γ_w.val.trace * μ₁ + γ_w.val.det = 0
      · obtain ⟨μ₁, hμ₁⟩ := hsplit; let μ₂ := γ_w.val.trace - μ₁; have htr : μ₁ + μ₂ = γ_w.val.trace := (by simp [μ₂]); have hdet : μ₁ * μ₂ = γ_w.val.det := (by linear_combination -hμ₁); have hγ_det : γ_w.val.det ≠ 0 := γ_w.det.ne_zero
        let u₁ := Units.mk0 μ₁ (fun h0 ↦ hγ_det (by rw [← hdet, h0, zero_mul])); let u₂ := Units.mk0 μ₂ (fun h0 ↦ hγ_det (by rw [← hdet, h0, mul_zero])); have hne : u₁ ≠ u₂ := fun heq ↦ hreg_w <| by have h12 : μ₁ = μ₂ := congrArg Units.val heq; rw [← htr, ← hdet, h12]; ring
        obtain ⟨y', hy'⟩ := exists_conj_diagGL_fin_two γ_w u₁ u₂ hne htr hdet; set D := TauCeti.diagGL ![u₁, u₂]; set M := y'⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc y'
        have hMD : M * Matrix.GeneralLinearGroup.map σ_loc D = D * M := by
          have hδ_comm : δ * Matrix.GeneralLinearGroup.map σ_loc γ_w = γ_w * δ := (by change locTwistedNorm σ_loc (p + 1) δ = γ_w * δ; rw [unram_locTwistedNorm_succ_right σ_loc p δ, locMap_sigma_pow_eq_one σ hσ_ord hw_fix]; rfl)
          calc M * Matrix.GeneralLinearGroup.map σ_loc D = y'⁻¹ * (δ * Matrix.GeneralLinearGroup.map σ_loc γ_w) * Matrix.GeneralLinearGroup.map σ_loc y' := by rw [← hy']; simp only [M, map_mul, map_inv]; group
            _ = D * M := by rw [hδ_comm, ← hy']; simp only [M]; group
        have htr_fix : σ_loc γ_w.val.trace = γ_w.val.trace := htr_eq ▸ RingHom.congr_fun (locMap_sigma_comp_incl hw σ hw_fix) γ.val.trace; have hdet_fix : σ_loc γ_w.val.det = γ_w.val.det := hdet_eq ▸ RingHom.congr_fun (locMap_sigma_comp_incl hw σ hw_fix) γ.val.det
        have hMD_entry (i j : Fin 2) : M.val i j * σ_loc (D.val j j) = D.val i i * M.val i j := by have h := congrArg (fun g : GL (Fin 2) (New.LocField w) ↦ g.val i j) hMD; rw [Units.val_mul M, Units.val_mul D, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h; fin_cases i <;> fin_cases j <;> simpa [D, Matrix.GeneralLinearGroup.map_apply] using h
        have hvanish (x : New.LocField w) (hx : x * μ₂ = μ₁ * x) : x = 0 := (mul_eq_zero.mp (by linear_combination -hx : (μ₁ - μ₂) * x = 0)).resolve_left (sub_ne_zero.mpr (Units.val_injective.ne hne))
        have hσμ₁ : σ_loc μ₁ = μ₁ ∨ σ_loc μ₁ = μ₂ := by
          have h0 := congrArg σ_loc hμ₁; rw [map_add, map_sub, map_pow, map_mul, htr_fix, hdet_fix, map_zero] at h0
          rcases mul_eq_zero.mp (by linear_combination h0 - (σ_loc μ₁) * htr + hdet : (σ_loc μ₁ - μ₁) * (σ_loc μ₁ - μ₂) = 0) with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (sub_eq_zero.mp h2)
        rcases hσμ₁ with hfix | hswap
        · have hfix2 : σ_loc μ₂ = μ₂ := sub_eq_zero.mp (by have hsum := congrArg σ_loc htr; rw [map_add, htr_fix, hfix] at hsum; linear_combination hsum - htr)
          have hM01 : M.val 0 1 = 0 := hvanish _ (by have h := hMD_entry 0 1; simp [D, u₁, u₂, hfix2] at h; exact h); have hM10 : M.val 1 0 = 0 := hvanish _ (by have h := hMD_entry 1 0; simp [D, u₁, u₂, hfix] at h; rw [mul_comm (M.val 1 0), ← h, mul_comm])
          have := split_diag_finite hw σ hσ_ord hw_fix rfl hy' hne (locCentralizer_comm hreg_w) hfin_S hM01 hM10; exact Set.toFinite _
        · have hswap2 : σ_loc μ₂ = μ₁ := sub_eq_zero.mp (by have hsum := congrArg σ_loc htr; rw [map_add, htr_fix, hswap] at hsum; linear_combination hsum - htr)
          have hM00 : M.val 0 0 = 0 := hvanish _ (by have h := hMD_entry 0 0; simp [D, u₁, u₂, hswap] at h; exact h); have hM11 : M.val 1 1 = 0 := hvanish _ (by have h := hMD_entry 1 1; simp [D, u₁, u₂, hswap2] at h; rw [mul_comm (M.val 1 1), ← h, mul_comm])
          exact split_antidiag_finite σ_loc (valued_locMap_sigma σ hw_fix) hy' hne hfin_S hC₂ hM00 hM11
      · push Not at hsplit; have := elliptic_finite_index_compactModCenter γ_w hreg_w hsplit; exact finite_image_quot_of_cosets hfin_S (Set.toFinite _)
    let φ : (H_ord ⧸ (H_tw' ⊔ S_a')) → DoubleCoset.Quotient (H_tw : Set G) (ZK : Set G) :=
      Quotient.lift (fun s : H_ord ↦ DoubleCoset.mk H_tw ZK (s.val * a₀)) fun s₁ s₂ hs ↦ by
        obtain ⟨t, ht, k_a, ⟨_, hk_conj⟩, htk⟩ := (mem_sup_of_comm (locCentralizer_comm hreg_w)).mp (QuotientGroup.leftRel_apply.mp hs)
        change k_a.val ∈ ConjAct.toConjAct a₀ • ZK at hk_conj; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv] at hk_conj
        have h1 : s₂.val = s₁.val * (t.val * k_a.val) := (by simpa [Subgroup.coe_mul] using (congrArg (fun x : H_ord ↦ s₁.val * x.val) htk).symm)
        exact DoubleCoset.eq.mpr ⟨t, ht, _, hk_conj, by rw [h1, ← mul_assoc s₁.val t.val, ← Subgroup.coe_mul, locCentralizer_comm hreg_w s₁ t, Subgroup.coe_mul]; group⟩
    have hsub_fib : S_tw ∩ π ⁻¹' {y} ⊆ φ '' (q₂ '' E) := by
      rintro q ⟨⟨z, hz⟩, hqy⟩
      have heq : DoubleCoset.mk H_ord ZK a₀ = DoubleCoset.mk H_ord ZK q.out := (Quotient.out_eq y).trans (hqy.symm.trans (by simpa [π] using (congrArg π (Quotient.out_eq q)).symm))
      obtain ⟨s, hs, k, hk, hq_out⟩ := DoubleCoset.eq.mp heq; obtain ⟨z₁, k', hk', hk_eq⟩ := mem_locCenter_sup_iff.mp hk
      have hsE : (⟨s, hs⟩ : H_ord) ∈ E := by
        set c₁ := (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (q.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc q.out)
        have hmap_sc : Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁) = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map σ_loc.toMonoidHom z₁) := Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
        have hsa_eq : (s * a₀)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (s * a₀) = Matrix.GeneralLinearGroup.scalar (Fin 2) (z₁ * z * (Units.map σ_loc.toMonoidHom z₁)⁻¹) * (k' * c₁ * (Matrix.GeneralLinearGroup.map σ_loc k')⁻¹) := by
          have hq1 : q.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc q.out = Matrix.GeneralLinearGroup.scalar (Fin 2) z * c₁ := (by simp [c₁]); rw [show s * a₀ = q.out * k'⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁)⁻¹ by rw [hq_out, hk_eq]; group]; simp only [mul_inv_rev, inv_inv, map_mul, map_inv, hmap_sc]
          calc _ = Matrix.GeneralLinearGroup.scalar (Fin 2) z₁ * (k' * (q.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc q.out)) * (Matrix.GeneralLinearGroup.map σ_loc k')⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map σ_loc.toMonoidHom z₁))⁻¹ := by group
            _ = Matrix.GeneralLinearGroup.scalar (Fin 2) z₁ * Matrix.GeneralLinearGroup.scalar (Fin 2) z * (k' * c₁ * (Matrix.GeneralLinearGroup.map σ_loc k')⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map σ_loc.toMonoidHom z₁)⁻¹ := by rw [hq1, ← mul_assoc k', ← Matrix.GeneralLinearGroup.scalar_commute z k', mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁), map_inv]; group
            _ = _ := by rw [mul_assoc (_ * _), ← Matrix.GeneralLinearGroup.scalar_commute (Units.map σ_loc.toMonoidHom z₁)⁻¹]; simp only [map_inv, mul_assoc]
        refine ⟨z₁ * z * (Units.map σ_loc.toMonoidHom z₁)⁻¹, ?_⟩
        rw [show s⁻¹ * θ s = a₀ * ((s * a₀)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (s * a₀)) * (δ * Matrix.GeneralLinearGroup.map σ_loc a₀)⁻¹ by simp only [θ, mul_inv_rev, map_mul]; group, hsa_eq]
        rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) (z₁ * z * (Units.map σ_loc.toMonoidHom z₁)⁻¹))⁻¹ * (a₀ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (z₁ * z * (Units.map σ_loc.toMonoidHom z₁)⁻¹) * (k' * c₁ * (Matrix.GeneralLinearGroup.map σ_loc k')⁻¹)) * (δ * Matrix.GeneralLinearGroup.map σ_loc a₀)⁻¹) = a₀ * (k' * c₁ * (Matrix.GeneralLinearGroup.map σ_loc k')⁻¹) * (δ * Matrix.GeneralLinearGroup.map σ_loc a₀)⁻¹ by rw [← mul_assoc a₀, ← mul_assoc a₀, ← Matrix.GeneralLinearGroup.scalar_commute]; group]
        exact Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨a₀, rfl, _, Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨k', hk', c₁, hz, rfl⟩, _, ⟨k', hk', by simp⟩, rfl⟩, rfl⟩, _, rfl, rfl⟩
      refine ⟨q₂ ⟨s, hs⟩, ⟨⟨s, hs⟩, hsE, rfl⟩, ?_⟩; change DoubleCoset.mk H_tw ZK (s * a₀) = q; rw [← Quotient.out_eq q]; exact (DoubleCoset.eq.mpr ⟨1, H_tw.one_mem, k⁻¹, ZK.inv_mem hk, by rw [hq_out]; group⟩).symm
    exact (hE_fin.image φ).subset hsub_fib
  exact (hπ_fin.biUnion hfib_fin).subset fun q hq ↦ Set.mem_iUnion₂.mpr ⟨π q, ⟨q, hq, rfl⟩, hq, rfl⟩

end LocalSupportTwisted
end Lib.HilbertGalois.BaseChange
