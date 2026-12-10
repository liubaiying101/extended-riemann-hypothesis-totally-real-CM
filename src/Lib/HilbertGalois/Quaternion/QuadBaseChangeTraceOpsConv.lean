module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Tactic.Lemma

/-!
# Pure-tensor convolution multiplicativity and local Hecke operators

Proves `gl2Conv_pureTensorGL2`, `gl2ConvOp_pureTensorGL2_single`, and `heckeTestFn_eq_pureTensorGL2`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

section PureTensorConv

variable {K : Type} [Field K] [NumberField K]

theorem gl2Conv_pureTensorGL2
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))}
    {K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v))}
    (hL : ∀ g, g ∈ L ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v)
    (S : Finset (New.FinPlace K))
    {f₁ f₂ : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ}
    (hf₁ : ∀ v ∈ S, IsLocalTestFn (K_loc v) (f₁ v))
    (hf₂ : ∀ v ∈ S, IsLocalTestFn (K_loc v) (f₂ v)) :
    gl2Conv L (pureTensorGL2 K_loc S f₁) (pureTensorGL2 K_loc S f₂) =
      pureTensorGL2 K_loc S (fun v ↦ localConv v (K_loc v) (f₁ v) (f₂ v)) := by
  ext g
  simp only [gl2Conv, pureTensorGL2]
  by_cases hg : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h]
    let T (v : S) : Finset (GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1) := (hf₁ v.1 v.2).2.2.toFinset
    let emb : (∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1) →
        GL (Fin 2) (New.𝔸f K) ⧸ L := fun r ↦
      QuotientGroup.mk (prodSinglePlaceGL_exists S fun v ↦
        if hv : v ∈ S then (r ⟨v, hv⟩).out else 1).choose
    have hemb_spec (r : ∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1) :
        let x := (prodSinglePlaceGL_exists S fun v ↦
          if hv : v ∈ S then (r ⟨v, hv⟩).out else 1).choose
        (∀ v : S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) x = (r v).out) ∧
        (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) x = 1) := by
      have hs := (prodSinglePlaceGL_exists S fun v ↦
        if hv : v ∈ S then (r ⟨v, hv⟩).out else 1).choose_spec
      exact ⟨fun v ↦ by simpa [v.2] using hs.1 v.1 v.2, hs.2⟩
    have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦ by
      funext v
      have hm := (hL _).mp (QuotientGroup.eq.mp h) v.1
      rw [map_mul, map_inv, (hemb_spec r₁).1 v, (hemb_spec r₂).1 v] at hm
      simpa [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hm :
        (QuotientGroup.mk (r₁ v).out : _ ⧸ K_loc v.1) = QuotientGroup.mk (r₂ v).out)
    let P : Finset (∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1) := Fintype.piFinset T
    rw [tsum_eq_sum (s := P.image emb) fun q hq ↦ ?_]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
      have hterm (r : ∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1) :
          (if ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (emb r).out ∈ K_loc v then
            ∏ v ∈ S, f₁ v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (emb r).out) else 0) *
          (if ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) ((emb r).out⁻¹ * g) ∈ K_loc v then
            ∏ v ∈ S, f₂ v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) ((emb r).out⁻¹ * g)) else 0) =
          ∏ v : S, f₁ v.1 (r v).out *
            f₂ v.1 ((r v).out⁻¹ * Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g) := by
        obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L
          (prodSinglePlaceGL_exists S fun v ↦ if hv : v ∈ S then (r ⟨v, hv⟩).out else 1).choose
        have hk' := (hL k.1).mp k.2
        have h1 : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (emb r).out ∈ K_loc v :=
          fun v hv ↦ by
            rw [show (emb r).out = _ * k.1 from hk, map_mul, (hemb_spec r).2 v hv, one_mul]
            exact hk' v
        have h2 : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) ((emb r).out⁻¹ * g) ∈ K_loc v :=
          fun v hv ↦ by rw [map_mul, map_inv]; exact (K_loc v).mul_mem ((K_loc v).inv_mem (h1 v hv)) (hg v hv)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hmv : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) (emb r).out =
            (r v).out * Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) k.1 := by
          rw [show (emb r).out = _ * k.1 from hk, map_mul, (hemb_spec r).1 v]
        rw [map_mul, map_inv, hmv, (hf₁ v.1 v.2).2.1 _ (hk' v.1), mul_inv_rev, mul_assoc,
          (hf₂ v.1 v.2).1 _ ((K_loc v.1).inv_mem (hk' v.1))]
      simp_rw [hterm]
      dsimp only [P]
      rw [← Finset.prod_coe_sort S,
        ← Finset.prod_univ_sum (t := T) (f := fun (v : S) r ↦
          f₁ v.1 r.out * f₂ v.1 (r.out⁻¹ * Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g))]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [localConv, tsum_eq_sum (s := T v) fun r hr ↦ ?_]
      have h0 : f₁ v.1 r.out = 0 := by
        by_contra hne; exact hr ((hf₁ v.1 v.2).2.2.mem_toFinset.mpr hne)
      simp [h0]
    · by_cases h1 : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out ∈ K_loc v
      · by_cases h2 : ∀ v : S, f₁ v.1 (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) q.out) ≠ 0
        · exfalso; apply hq
          let r : ∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1 := fun v ↦
            QuotientGroup.mk (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) q.out)
          refine Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr fun v ↦ ?_, ?_⟩
          · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K_loc v.1)
              (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) q.out)
            exact (hf₁ v.1 v.2).2.2.mem_toFinset.mpr (by
              change f₁ v.1 (r v).out ≠ 0; dsimp only [r]
              rw [hk, (hf₁ v.1 v.2).2.1 k.1 k.2]; exact h2 v)
          · rw [← QuotientGroup.out_eq' q]
            refine QuotientGroup.eq.mpr ((hL _).mpr fun v ↦ ?_)
            rw [map_mul, map_inv]
            by_cases hv : v ∈ S
            · rw [(hemb_spec r).1 ⟨v, hv⟩]
              exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (r ⟨v, hv⟩))
            · rw [(hemb_spec r).2 v hv, inv_one, one_mul]; exact h1 v hv
        · push Not at h2; obtain ⟨v, hv⟩ := h2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Finset.prod_eq_zero (i := v.1) v.2 hv,
            zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]
    have hzero (q : GL (Fin 2) (New.𝔸f K) ⧸ L) :
        (if ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out ∈ K_loc v then
          ∏ v ∈ S, f₁ v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out) else 0) *
        (if ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (q.out⁻¹ * g) ∈ K_loc v then
          ∏ v ∈ S, f₂ v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (q.out⁻¹ * g)) else 0) = 0 := by
      by_cases h1 : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out ∈ K_loc v
      · have h2 : ¬ ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (q.out⁻¹ * g) ∈ K_loc v := by
          intro h2; apply hg; intro v hv
          have := (K_loc v).mul_mem (h1 v hv) (h2 v hv)
          rwa [← map_mul, mul_inv_cancel_left] at this
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
    simp_rw [hzero]; exact tsum_zero

lemma gl2ConvOp_pureTensorGL2_single
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))}
    {K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v))}
    (hL : ∀ g, g ∈ L ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v)
    (v : New.FinPlace K) {f : ∀ u : New.FinPlace K, GL (Fin 2) (New.LocField u) → ℂ}
    (hf : IsLocalTestFn (K_loc v) (f v))
    {h : AdelicFn K} (hh : ∀ u ∈ L, ∀ z g, h z (g * u) = h z g) (z : HilbertHalfSpace K)
    (g : GL (Fin 2) (New.𝔸f K)) :
    gl2ConvOp L (pureTensorGL2 K_loc {v} f) h z g =
      ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_loc v,
        f v r.out * h z (g * singlePlaceGL v r.out) := by
  let emb : GL (Fin 2) (New.LocField v) ⧸ K_loc v → GL (Fin 2) (New.𝔸f K) ⧸ L :=
    fun r ↦ QuotientGroup.mk (singlePlaceGL v r.out)
  have hemb_inj : Function.Injective emb := fun r₁ r₂ heq ↦ by
    have hm := (hL _).mp (QuotientGroup.eq.mp heq) v
    rw [map_mul, map_inv, map_adeleEvalRingHom_singlePlaceGL_self,
      map_adeleEvalRingHom_singlePlaceGL_self] at hm
    simpa [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hm :
      (QuotientGroup.mk r₁.out : _ ⧸ K_loc v) = QuotientGroup.mk r₂.out)
  let T := hf.2.2.toFinset
  rw [gl2ConvOp, tsum_eq_sum (s := T.image emb) fun q hq ↦ ?_,
    Finset.sum_image fun _ _ _ _ he ↦ hemb_inj he,
    tsum_eq_sum (s := T) fun r hr ↦ by
      have h0 : f v r.out = 0 := by by_contra hne; exact hr (hf.2.2.mem_toFinset.mpr hne)
      simp [h0]]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L (singlePlaceGL v r.out)
    have hk' := (hL k.1).mp k.2
    have hout : ∀ u ∉ ({v} : Finset _), Matrix.GeneralLinearGroup.map (adeleEvalRingHom u)
        (emb r).out ∈ K_loc u := fun u hu ↦ by
      have hne : u ≠ v := Finset.notMem_singleton.mp hu
      rw [show (emb r).out = singlePlaceGL v r.out * k.1 from hk, map_mul,
        map_adeleEvalRingHom_singlePlaceGL_ne hne, one_mul]
      exact hk' u
    rw [pureTensorGL2, ite_eq_left_iff.mpr fun hc ↦ absurd hout hc, Finset.prod_singleton,
      show (emb r).out = singlePlaceGL v r.out * k.1 from hk, map_mul,
      map_adeleEvalRingHom_singlePlaceGL_self, hf.2.1 _ (hk' v), ← mul_assoc, hh k.1 k.2]
  · by_cases h1 : ∀ u ∉ ({v} : Finset _),
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) q.out ∈ K_loc u
    · by_cases h2 : f v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out) ≠ 0
      · exfalso; apply hq
        let r : GL (Fin 2) (New.LocField v) ⧸ K_loc v :=
          QuotientGroup.mk (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out)
        obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K_loc v)
          (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) q.out)
        refine Finset.mem_image.mpr ⟨r, hf.2.2.mem_toFinset.mpr (by
          change f v r.out ≠ 0; dsimp only [r]; rwa [hk, hf.2.1 k.1 k.2]), ?_⟩
        rw [← QuotientGroup.out_eq' q]
        refine QuotientGroup.eq.mpr ((hL _).mpr fun u ↦ ?_)
        rw [map_mul, map_inv]
        by_cases huv : u = v
        · subst huv; rw [map_adeleEvalRingHom_singlePlaceGL_self]
          exact QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
        · rw [map_adeleEvalRingHom_singlePlaceGL_ne huv, inv_one, one_mul]
          exact h1 u (Finset.notMem_singleton.mpr huv)
      · push Not at h2
        rw [pureTensorGL2, ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, Finset.prod_singleton, h2,
          zero_mul]
    · rw [pureTensorGL2, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, zero_mul]

end PureTensorConv

section LocalHecke

variable {K : Type} [Field K] [NumberField K]

/-- Canonical diagonal uniformizer matrix `diag(ϖ_v, 1) ∈ GL₂(K_v)`. -/
def localHeckeDiag (v : New.FinPlace K) : GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
    (by simp [Matrix.det_diagonal])

/-- Local Hecke double-coset indicator `1_{K₁(𝔫)_v diag(ϖ_v, 1) K₁(𝔫)_v}`. -/
def localHeckeK1 (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  if g ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (localK1 𝔫 v : Set _) (localK1 𝔫 v)
  then 1 else 0

lemma localHeckeK1_eq_localSphericalHeckeT (𝔫 : (Ideal (𝓞 K))⁰) {v : New.FinPlace K}
    (hv : ¬ v.asIdeal ∣ 𝔫.1) : localHeckeK1 𝔫 v = localSphericalHeckeT v := by
  ext g
  have hdiag : localHeckeDiag v =
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
        (by simp [Matrix.det_diagonal]) := Units.ext rfl
  simp [localHeckeK1, localSphericalHeckeT, hdiag, localK1_eq_localIntGL_of_not_dvd 𝔫 hv]

lemma isLocalTestFn_localHeckeK1 (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K) :
    IsLocalTestFn (localK1 𝔫 v) (localHeckeK1 𝔫 v) := by
  let U := localK1 𝔫 v
  have hL (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ U) (g : GL (Fin 2) (New.LocField v)) :
      u * g ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (U : Set _) (U : Set _) ↔
        g ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (U : Set _) (U : Set _) :=
    ⟨fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
      DoubleCoset.mem_doubleCoset.mpr ⟨u⁻¹ * a, U.mul_mem (U.inv_mem hu) ha, b, hb, by
        rw [← inv_mul_cancel_left u g, he]; group⟩,
     fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
      DoubleCoset.mem_doubleCoset.mpr ⟨u * a, U.mul_mem hu ha, b, hb, by rw [he]; group⟩⟩
  have hR (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ U) (g : GL (Fin 2) (New.LocField v)) :
      g * u ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (U : Set _) (U : Set _) ↔
        g ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (U : Set _) (U : Set _) :=
    ⟨fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
      DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * u⁻¹, U.mul_mem hb (U.inv_mem hu), by
        rw [← mul_inv_cancel_right g u, he]; group⟩,
     fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
      DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * u, U.mul_mem hb hu, by rw [he]; group⟩⟩
  refine ⟨fun u hu g ↦ by dsimp only [localHeckeK1]; rw [hL u hu g],
    fun u hu g ↦ by dsimp only [localHeckeK1]; rw [hR u hu g], ?_⟩
  have : DiscreteTopology (GL (Fin 2) (New.LocField v) ⧸ U) :=
    QuotientGroup.discreteTopology (isOpen_localK1 𝔫 v)
  have hdc : IsCompact (DoubleCoset.doubleCoset (localHeckeDiag v) (U : Set _) (U : Set _)) := by
    have heq : DoubleCoset.doubleCoset (localHeckeDiag v) (U : Set _) (U : Set _) =
        ((U : Set _) * {localHeckeDiag v}) * (U : Set _) := by
      ext x; simp only [DoubleCoset.mem_doubleCoset, Set.mem_mul, Set.mem_singleton_iff,
        SetLike.mem_coe]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, h.symm⟩,
        fun ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩⟩
    rw [heq]; exact ((isCompact_localK1 𝔫 v).mul isCompact_singleton).mul (isCompact_localK1 𝔫 v)
  refine ((hdc.image QuotientGroup.continuous_mk).finite_of_discrete).subset fun q hq ↦
    ⟨q.out, Classical.byContradiction fun hnot ↦ hq (ite_eq_right_iff.mpr fun h ↦ absurd h hnot),
      QuotientGroup.out_eq' q⟩

theorem heckeTestFn_eq_pureTensorGL2 (k : ℤ) (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K) :
    heckeTestFn k 𝔫 (primeIdeal0 v) =
      heckeNormFactor k (primeIdeal0 v) •
        pureTensorGL2 (localK1 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u) := by
  let g₀ := diagGL (idealIdele (FractionalIdeal.mk0 K (primeIdeal0 v))) 1
  let ϖ_val : New.𝔸f K := 1 + New.singleAdele v ((New.uniformizer v : New.LocField v) - 1)
  let ϖ_inv : New.𝔸f K := 1 + New.singleAdele v (((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val - 1)
  have hϖ_mul : ϖ_val * ϖ_inv = 1 := FiniteAdeleRing.ext K fun w ↦ by
    by_cases hw : w = v
    · subst hw; simp [ϖ_val, ϖ_inv]
    · simp [ϖ_val, ϖ_inv, hw]
  let ϖ : (New.𝔸f K)ˣ := ⟨ϖ_val, ϖ_inv, hϖ_mul, mul_comm ϖ_val ϖ_inv ▸ hϖ_mul⟩
  have hϖ_frac : toFractionalIdeal ϖ = FractionalIdeal.mk0 K (primeIdeal0 v) := by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 K (primeIdeal0 v))
    have hord (w : HeightOneSpectrum (𝓞 K)) : adicOrd t w = adicOrd ϖ w := by
      rw [← count_coe_toFractionalIdeal t w, ht, FractionalIdeal.coe_mk0]
      by_cases hw : w = v
      · subst hw; rw [show (primeIdeal0 w : Ideal (𝓞 K)) = w.asIdeal from rfl,
          FractionalIdeal.count_self, adicOrd_def]
        rw [show Valued.v ((ϖ : New.𝔸f K) w) = WithZero.exp (-1) by simp [ϖ, ϖ_val],
          WithZero.log_exp, neg_neg]
      · rw [count_eq_zero_of_not_dvd (not_dvd_of_ne hw), adicOrd_def,
          show (ϖ : New.𝔸f K) w = 1 by simp [ϖ, ϖ_val, hw], map_one, WithZero.log_one, neg_zero]
    rw [toFractionalIdeal_apply]; simp_rw [← hord]; rwa [← toFractionalIdeal_apply]
  have hsingle_eq : singlePlaceGL v (localHeckeDiag v) = diagGL ϖ 1 :=
    Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext K fun w ↦ by
      by_cases hw : w = v
      · subst hw; rw [singlePlaceGL_apply_self]
        fin_cases i <;> fin_cases j <;> simp [localHeckeDiag, diagGL, ϖ, ϖ_val]
      · rw [singlePlaceGL_apply_ne v (localHeckeDiag v) i j hw]
        fin_cases i <;> fin_cases j <;> simp [diagGL, ϖ, ϖ_val, hw]
  have hdc_eq : DoubleCoset.doubleCoset (singlePlaceGL v (localHeckeDiag v)) (K1 𝔫 : Set _) (K1 𝔫) =
      DoubleCoset.doubleCoset g₀ (K1 𝔫 : Set _) (K1 𝔫) := by
    refine DoubleCoset.doubleCoset_eq_of_mem ?_
    let u := (idealIdele (FractionalIdeal.mk0 K (primeIdeal0 v)))⁻¹ * ϖ
    have hu : u ∈ integralUnits (𝓞 K) K := by
      rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
        toFractionalIdeal_idealIdele, hϖ_frac, inv_mul_cancel]
    refine DoubleCoset.mem_doubleCoset.mpr ⟨1, (K1 𝔫).one_mem, diagGL u 1,
      diagGL_mem_K1_of_mem_integralUnits 𝔫 hu, ?_⟩
    rw [hsingle_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, diagGL, u]
  have hiff (g : GL (Fin 2) (New.𝔸f K)) : g ∈ DoubleCoset.doubleCoset g₀ (K1 𝔫 : Set _) (K1 𝔫) ↔
      (∀ u ∉ ({v} : Finset _), Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) g ∈ localK1 𝔫 u) ∧
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈
        DoubleCoset.doubleCoset (localHeckeDiag v) (localK1 𝔫 v : Set _) (localK1 𝔫 v) := by
    rw [← hdc_eq]
    constructor
    · rintro h
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
      have h1 := (mem_K1_iff_forall_evalAt 𝔫 k₁).mp hk₁
      have h2 := (mem_K1_iff_forall_evalAt 𝔫 k₂).mp hk₂
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · have hne : u ≠ v := Finset.notMem_singleton.mp hu
        rw [map_mul, map_mul, map_adeleEvalRingHom_singlePlaceGL_ne hne, mul_one]
        exact (localK1 𝔫 u).mul_mem (h1 u) (h2 u)
      · rw [map_mul, map_mul, map_adeleEvalRingHom_singlePlaceGL_self]
        exact DoubleCoset.mem_doubleCoset.mpr ⟨_, h1 v, _, h2 v, rfl⟩
    · rintro ⟨hout, hdv⟩
      obtain ⟨a, ha, b, hb, hgv⟩ := DoubleCoset.mem_doubleCoset.mp hdv
      let k₁ := singlePlaceGL v a
      let k₂ := (singlePlaceGL v (localHeckeDiag v))⁻¹ * k₁⁻¹ * g
      have hk₁ : k₁ ∈ K1 𝔫 := ha
      have hk₂ : k₂ ∈ K1 𝔫 := (mem_K1_iff_forall_evalAt 𝔫 k₂).mpr fun u ↦ by
        simp only [k₂, k₁, map_mul, map_inv]
        by_cases huv : u = v
        · subst huv
          rw [map_adeleEvalRingHom_singlePlaceGL_self, map_adeleEvalRingHom_singlePlaceGL_self, hgv]
          simpa [mul_assoc] using hb
        · rw [map_adeleEvalRingHom_singlePlaceGL_ne huv,
            map_adeleEvalRingHom_singlePlaceGL_ne huv, inv_one, one_mul, one_mul]
          exact hout u (Finset.notMem_singleton.mpr huv)
      exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, by simp [k₂, mul_assoc]⟩
  ext g
  change (if g ∈ DoubleCoset.doubleCoset g₀ (K1 𝔫 : Set _) (K1 𝔫)
      then heckeNormFactor k (primeIdeal0 v) else 0) =
    heckeNormFactor k (primeIdeal0 v) *
      (if ∀ u ∉ ({v} : Finset _), Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) g ∈ localK1 𝔫 u
        then ∏ u ∈ ({v} : Finset _), localHeckeK1 𝔫 u (Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) g)
        else 0)
  rw [Finset.prod_singleton, localHeckeK1]
  by_cases h1 : ∀ u ∉ ({v} : Finset _),
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) g ∈ localK1 𝔫 u
  · by_cases h2 : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈
        DoubleCoset.doubleCoset (localHeckeDiag v) (localK1 𝔫 v : Set _) (localK1 𝔫 v)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff g |>.mpr ⟨h1, h2⟩) h,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff g |>.mp h).2 h2,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff g |>.mp h).1 h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1, mul_zero]

theorem gl2ConvOp_pureTensorGL2_localHeckeK1_eq_heckeT
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} (hv : v ∉ quadRamSet F d)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫)
        (heckeNormFactor k (primeIdeal0 v) •
          pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)) f =
      heckeT k 𝔫 (primeIdeal0 v) f := by
  have hloc_v : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hv]
  have hf_K1 : ∀ u ∈ K1 𝔫, ∀ z g, f z (g * u) = f z g := mem_invariantSubmodule_iff.mp hf
  have hf_ram : ∀ u ∈ quadRamBaseSubgroup F d 𝔫, ∀ z g, f z (g * u) = f z g :=
    fun u hu ↦ hf_K1 u hu.1
  have h1 : gl2ConvOp (quadRamBaseSubgroup F d 𝔫)
      (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)) f =
      gl2ConvOp (K1 𝔫) (pureTensorGL2 (localK1 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)) f := by
    ext z g
    rw [gl2ConvOp_pureTensorGL2_single (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) v
        (hloc_v ▸ isLocalTestFn_localHeckeK1 𝔫 v) hf_ram,
      gl2ConvOp_pureTensorGL2_single (mem_K1_iff_forall_evalAt 𝔫) v
        (isLocalTestFn_localHeckeK1 𝔫 v) hf_K1]
    let heq : (GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v) ≃
        (GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v) :=
      { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
          QuotientGroup.eq.mpr (hloc_v ▸ QuotientGroup.leftRel_apply.mp h)
        invFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
          QuotientGroup.eq.mpr (hloc_v.symm ▸ QuotientGroup.leftRel_apply.mp h)
        left_inv := Quotient.ind fun _ ↦ rfl
        right_inv := Quotient.ind fun _ ↦ rfl }
    rw [← heq.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (localK1 𝔫 v) r.out
    have hmk : heq r = QuotientGroup.mk (s := localK1 𝔫 v) r.out := by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      rfl
    have hout : (heq r).out = r.out * u.1 := by simpa [hmk] using hu
    rw [hout, (isLocalTestFn_localHeckeK1 𝔫 v).2.1 u.1 u.2, map_mul, ← mul_assoc,
      hf_K1 (singlePlaceGL v u.1) u.2]
  have hsmul : ∀ (L : Subgroup (GL (Fin 2) (New.𝔸f F))) (c : ℂ) (φ : GL (Fin 2) (New.𝔸f F) → ℂ),
      gl2ConvOp L (c • φ) f = c • gl2ConvOp L φ f := fun L c φ ↦ by
    ext z g; simp only [gl2ConvOp, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  rw [hsmul, h1, ← hsmul, ← heckeTestFn_eq_pureTensorGL2, gl2ConvOp_heckeTestFn_eq_heckeT k 𝔫 v hf]

end LocalHecke

end Lib.HilbertGalois
