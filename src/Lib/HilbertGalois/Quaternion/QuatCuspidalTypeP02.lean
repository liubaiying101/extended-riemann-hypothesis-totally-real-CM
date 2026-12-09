module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP01
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma quatHeckeT_eq_of_isMaximalCompactAt (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hK_max : IsMaximalCompactAt D K v φ_v)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ u ∈ K, ∀ g, f (g * u) = f g) (g : D.QuatAdelic) :
    let Kv := New.localIntGL (Fin 2) v
    let x₀ : GL (Fin 2) (New.LocField v) := TauCeti.diagGL ![New.uniformizer v, 1]
    haveI : Fintype (DoubleCoset.DecompQuotient Kv Kv x₀) :=
      @Fintype.ofFinite _ (finite_decompQuotient_localIntGL v x₀)
    quatHeckeT D v φ_v K f g = ∑ m : DoubleCoset.DecompQuotient Kv Kv x₀,
      f (g * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom
        ((m.out : GL (Fin 2) (New.LocField v)) * x₀))) := by
  classical
  let Kv := New.localIntGL (Fin 2) v
  let x₀ : GL (Fin 2) (New.LocField v) := TauCeti.diagGL ![New.uniformizer v, 1]
  have hKv : Kv = Subgroup.map (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) ⊤ := by
    ext m; simp [Kv, New.intGL]; rfl
  let had (h : GL (Fin 2) (New.LocField v)) : D.QuatAdelic := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom h)
  let ψ : D.QuatAdelic →* GL (Fin 2) (New.LocField v) := (Units.map φ_v.toMonoidHom).comp (D.evalAt v)
  have hK_map : K.map ψ = Kv := by
    rw [hKv]; ext m; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, ψ, MonoidHom.comp_apply]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ hK_max.2 k hk,
      fun ⟨gk, h⟩ ↦ ⟨had _, hK_max.1 gk, Units.ext <| by simp [had, evalAt_singleQuatUnit_self', h]⟩⟩
  let H : Subgroup D.QuatAdelic :=
    { carrier := {z | ∃ k ∈ K, ∀ w ≠ v, D.evalAt w z = D.evalAt w k}, one_mem' := ⟨1, K.one_mem, fun _ _ ↦ rfl⟩
      mul_mem' := fun ⟨ka, hka, ha⟩ ⟨kb, hkb, hb⟩ ↦ ⟨ka * kb, K.mul_mem hka hkb, fun w hw ↦ by simp [ha w hw, hb w hw]⟩
      inv_mem' := fun ⟨ka, hka, ha⟩ ↦ ⟨ka⁻¹, K.inv_mem hka, fun w hw ↦ by simp [ha w hw]⟩ }
  have hψg₀ : ψ (had x₀) = x₀ := Units.ext <| by simp [ψ, had, evalAt_singleQuatUnit_self']
  let e0 := DoubleCoset.decompQuotientEquivMapOfKerInfLe ψ K K H (had x₀) hψg₀
    (fun k hk ↦ ⟨k, hk, fun _ _ ↦ rfl⟩) (fun y hy ↦ ⟨y, hy, fun w hw ↦ by simp [had, evalAt_singleQuatUnit_ne' hw]⟩)
    (fun z ⟨hzker, k, hk, hzk⟩ ↦ by
      have hz_v : D.evalAt v z = 1 := Units.ext <| by
        simpa [ψ] using congrArg Units.val (congrArg (Units.map φ_v.symm.toMonoidHom) hzker)
      have hzeq : z = (D.singleQuatUnit v (D.evalAt v k))⁻¹ * k := quatAdelic_ext' fun w ↦ by
        by_cases hw : w = v
        · subst hw; simp [hz_v, evalAt_singleQuatUnit_self']
        · simp [hzk w hw, evalAt_singleQuatUnit_ne' hw]
      rw [hzeq]; exact K.mul_mem (K.inv_mem (eval_singleQuatUnit_mem_of_isMaximalCompactAt' D v φ_v K hK_max hk)) hk)
  let e' : DoubleCoset.DecompQuotient K K (had x₀) ≃ DoubleCoset.DecompQuotient Kv Kv x₀ :=
    e0.trans (Equiv.cast (congrArg (fun H : Subgroup _ ↦ DoubleCoset.DecompQuotient H H x₀) hK_map))
  have he' (q : DoubleCoset.DecompQuotient K K (had x₀)) :
      ∃ hk : ψ q.out ∈ Kv, e' q = QuotientGroup.mk ⟨ψ q.out, hk⟩ := by
    refine ⟨hK_map ▸ Subgroup.mem_map.mpr ⟨q.out, q.out.2, rfl⟩, ?_⟩
    have h1 : e0 q = QuotientGroup.mk (ψ.subgroupMap K q.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact DoubleCoset.decompQuotientEquivMapOfKerInfLe_mk ψ K K H (had x₀) hψg₀ _ _ _ q.out
    change Equiv.cast _ (e0 q) = _
    rw [h1]
    exact decompQuotient_cast_mk hK_map x₀ (ψ.subgroupMap K q.out)
  have : Finite (DoubleCoset.DecompQuotient K K (had x₀)) := finite_decompQuotient_quat hopen hcpt _
  have : Fintype (DoubleCoset.DecompQuotient K K (had x₀)) := Fintype.ofFinite _
  let _ : Fintype (DoubleCoset.DecompQuotient Kv Kv x₀) :=
    @Fintype.ofFinite _ (finite_decompQuotient_localIntGL v x₀)
  change quatHeckeOp (had x₀) K f g = _
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  convert Fintype.sum_equiv e' _ _ fun q ↦ ?_
  dsimp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨hk, hq_mk⟩ := he' q
  obtain ⟨gk, hgk⟩ := DoubleCoset.conj_mem_of_mk_eq x₀ ((QuotientGroup.out_eq' (e' q)).trans hq_mk)
  have hkv_K : had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψ q.out) * x₀) ∈ K := by
    rw [show had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψ q.out) * x₀) =
      D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) gk)) from
      congrArg (D.singleQuatUnit v) (congrArg (Units.map φ_v.symm.toMonoidHom) hgk.symm)]; exact hK_max.1 gk
  let r := D.singleQuatUnit v (D.evalAt v q.out)
  have hr_K : r ∈ K := eval_singleQuatUnit_mem_of_isMaximalCompactAt' D v φ_v K hK_max q.out.2
  have hr_eq : r = had (ψ q.out) := congrArg (D.singleQuatUnit v) (Units.ext <| by simp [ψ])
  have hcomm : had x₀ * (r⁻¹ * (q.out : D.QuatAdelic)) = (r⁻¹ * (q.out : D.QuatAdelic)) * had x₀ :=
    quatAdelic_ext' fun w ↦ by
      simp only [map_mul, map_inv]
      by_cases hw : w = v
      · subst hw; simp [r, evalAt_singleQuatUnit_self']
      · simp [r, had, evalAt_singleQuatUnit_ne' hw]
  have hmul (a b : GL (Fin 2) (New.LocField v)) : had (a * b) = had a * had b := by simp [had, map_mul]
  have h1 : had ((e' q).out * x₀) * had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψ q.out) * x₀) = r * had x₀ := by
    rw [← hmul, show ((e' q).out : GL (Fin 2) (New.LocField v)) * x₀ *
      (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψ q.out) * x₀) = ψ q.out * x₀ by group, hmul, hr_eq]
  have hrear : g * ((q.out : D.QuatAdelic) * had x₀) =
      (g * had ((e' q).out * x₀)) *
        (had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψ q.out) * x₀) * (r⁻¹ * (q.out : D.QuatAdelic))) := by
    conv_lhs => rw [← mul_inv_cancel_left r (q.out : D.QuatAdelic), mul_assoc r, ← hcomm, ← mul_assoc r, ← h1]
    simp only [mul_assoc]
  rw [hrear]
  exact hf _ (K.mul_mem hkv_K (K.mul_mem (K.inv_mem hr_K) q.out.2)) _

omit [IsTotallyReal F] in
lemma v_natCast_le_one (v₀ : New.FinPlace F) (n : ℕ) :
    Valued.v (n : New.LocField v₀) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (Valuation.map_add_le_max' _ _ _).trans (max_le ih (by simp))

end Lib.HilbertGalois.QCT
