module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnfold
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnram
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax

/-!
# Base adelic-to-local orbital factorization

* `base_orbital_adelicPureTensor_conj_eq_prod`, `base_orbital_adelicPureTensor_eq_prod`:
  global-to-local factorization of orbital sums of pure tensors.
* `base_orbital_shifted_adelicPureTensor_conj_eq_prod`, `base_orbital_shifted_adelicPureTensor_eq_prod`:
  shifted variants.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section BaseFactor

variable {F : Type} [Field F] [NumberField F]

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- **Base adelic-to-local orbital factorization** for `adelicPureTensor S f` under local conjugation invariance. -/
theorem base_orbital_adelicPureTensor_conj_eq_prod {δ : GL (Fin 2) F}
    (hδ : IsTotallyImaginaryElliptic δ) (_htr : δ.1.trace ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S) (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (f : ∀ v, GL (Fin 2) (New.LocField v) → ℂ) (hfS : ∀ v ∈ S, IsLocalConjTestFn (localK1 𝔫 v) (f v))
    (_hf_off : ∀ v ∉ S, f v = localSphericalUnit v) :
    ∑' q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer δ)),
        (genStabCard diagEmb (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          adelicPureTensor S f (q.out⁻¹ * diagEmb δ * q.out) =
      baseFactorTau δ 𝔫 * ∏ v ∈ S, ∑' q : DoubleCoset.Quotient
          (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
          (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
          f v (q.out⁻¹ * evalGL v (diagEmb δ) * q.out) := by
  let T_A := adelicCent δ; let L := (elemCentralizer δ).map diagEmb; let M := adelicCentMax δ
  let Z_A := (gl2CenterUnitsIn 𝔫).map diagEmb; let K := K1 𝔫
  let TL : ∀ v, Subgroup (GL (Fin 2) (New.LocField v)) := fun v ↦ Subgroup.centralizer {evalGL v (diagEmb δ)}
  let KL := localK1 𝔫; let ML : ∀ v, Subgroup (GL (Fin 2) (New.LocField v)) := fun v ↦ maxCompactSubgroup (TL v)
  let g_fn : GL (Fin 2) (New.𝔸f F) → ℂ := fun a ↦ adelicPureTensor S f (a⁻¹ * diagEmb δ * a)
  let fL : ∀ v, GL (Fin 2) (New.LocField v) → ℂ := fun v x ↦ f v (x⁻¹ * evalGL v (diagEmb δ) * x)
  have hLT : L ≤ T_A := elemCentralizer_map_le_adelicCent δ
  have hMT : M ≤ T_A := fun _ h ↦ h.1
  have hZ : Z_A ≤ L ⊓ K := by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, gl2CenterUnitsIn_le_elemCentralizer 𝔫 δ hz, rfl⟩, hz.2⟩
  have hg_T : ∀ t ∈ T_A, ∀ x, g_fn (t * x) = g_fn x := fun t ht x ↦ by
    have hcomm : t⁻¹ * diagEmb δ * t = diagEmb δ := by
      have hc : diagEmb δ * t = t * diagEmb δ := ht (diagEmb δ) rfl
      calc t⁻¹ * diagEmb δ * t = t⁻¹ * (t * diagEmb δ) := by rw [mul_assoc, hc]
        _ = diagEmb δ := by group
    dsimp only [g_fn]; rw [show (t * x)⁻¹ * diagEmb δ * (t * x) = x⁻¹ * (t⁻¹ * diagEmb δ * t) * x by group, hcomm]
  have hg_K : ∀ k ∈ K, ∀ x, g_fn (x * k) = g_fn x := fun k hk x ↦ by
    dsimp only [g_fn]; rw [show (x * k)⁻¹ * diagEmb δ * (x * k) = k⁻¹ * (x⁻¹ * diagEmb δ * x) * k by group]
    exact adelicPureTensor_conj_K1_of_conj 𝔫 S (fun v hv ↦ (hfS v hv).1) hk _
  have hg_rel : ∀ g₁ g₂, (genDoubleCoset diagEmb K (elemCentralizer δ)).r g₁ g₂ → g_fn g₁ = g_fn g₂ := by
    rintro g₁ g₂ ⟨t, u, rfl⟩; rw [hg_K u.1 u.2, hg_T (diagEmb t.1) (hLT ⟨t.1, t.2, rfl⟩)]
  have hKae : ∀ᶠ v : New.FinPlace F in Filter.cofinite, KL v = New.localIntGL (Fin 2) v := by
    have hfin : {v : New.FinPlace F | v.asIdeal ∣ 𝔫.1}.Finite :=
      Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
    filter_upwards [hfin.compl_mem_cofinite] with v hv; exact localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hv
  have hreal : ∀ (s : Finset (New.FinPlace F)) (g : ∀ v, GL (Fin 2) (New.LocField v)),
      ∃ a : GL (Fin 2) (New.𝔸f F), ∀ v, evalGL v a = if v ∈ s then g v else 1 := fun s g ↦
    ⟨finPlaceProdGL s g, fun v ↦ by split_ifs with hv; exact evalGL_finPlaceProdGL_of_mem hv g; exact evalGL_finPlaceProdGL_of_not_mem hv g⟩
  have hfinK : ∀ a : GL (Fin 2) (New.𝔸f F), {v | evalGL v a ∉ KL v}.Finite := fun a ↦ by
    have hint : ∀ᶠ v : New.FinPlace F in Filter.cofinite, evalGL v a ∈ New.localIntGL (Fin 2) v := by
      have hc (h : GL (Fin 2) (New.𝔸f F)) : ∀ᶠ v : New.FinPlace F in Filter.cofinite, ∀ i j, (evalGL v h).1 i j ∈ New.LocInt v :=
        Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
          filter_upwards [(h.1 i j).2] with v hv; exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr hv
      filter_upwards [(hc a).and (hc a⁻¹)] with v ⟨h1, h2⟩
      exact New.mem_intGL.mpr ⟨h1, fun i j ↦ by simpa [map_inv] using h2 i j⟩
    exact Filter.eventually_cofinite.mp (by filter_upwards [hint, hKae] with v hv hKv; rwa [hKv])
  have hMoff : ∀ v ∉ S, ML v ≤ TL v ⊓ KL v := fun v hv ↦ by
    have hδv : evalGL v (diagEmb δ) ∈ New.localIntGL (Fin 2) v := by_contra fun h ↦ hv (hSδ v h)
    have h2v : Valued.v (2 : New.LocField v) = 1 := by_contra fun h ↦ hv (hS2 v h)
    have hΔv : Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) = 1 :=
      by_contra fun h ↦ hv (hSΔ v h)
    dsimp only [ML, TL, KL]
    rw [maxCompactSubgroup_centralizer_eq_inf_localIntGL v hδv h2v hΔv,
      localK1_eq_localIntGL_of_not_dvd_factor 𝔫 (fun h ↦ hv (hSn v h))]
  have hsupp_off : ∀ a, g_fn a ≠ 0 → ∀ v ∉ S, ∃ t ∈ TL v, ∃ k ∈ KL v, evalGL v a = t * k := fun a ha v hv ↦ by
    have hout : evalGL v (a⁻¹ * diagEmb δ * a) ∈ New.localIntGL (Fin 2) v := by
      by_contra hnot; apply ha; simp [g_fn, adelicPureTensor]; exact fun h ↦ absurd (h v hv) hnot
    have hδv : evalGL v (diagEmb δ) ∈ New.localIntGL (Fin 2) v := by_contra fun h ↦ hv (hSδ v h)
    have hΔv : Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) = 1 :=
      by_contra fun h ↦ hv (hSΔ v h)
    rw [map_mul, map_mul, map_inv] at hout
    obtain ⟨t, ht, k, hk, heq⟩ := DoubleCoset.eq.mp ((doubleCoset_mem_localIntGL_iff_eq_one v hδv hΔv (evalGL v a)).mp hout)
    refine ⟨t⁻¹, (TL v).inv_mem ht, k⁻¹, ?_, by rw [show evalGL v a = t⁻¹ * (t * evalGL v a * k) * k⁻¹ by group, ← heq, mul_one]⟩
    dsimp only [KL]; rw [localK1_eq_localIntGL_of_not_dvd_factor 𝔫 (fun h ↦ hv (hSn v h))]
    exact (New.localIntGL (Fin 2) v).inv_mem hk
  have hsuppL : ∀ v ∈ S, {q : DoubleCoset.Quotient (TL v : Set _) (KL v : Set _) | fL v q.out ≠ 0}.Finite := fun v hv ↦
    finite_doubleCoset_support_of_isLocalConjTestFn v (KL v) (isOpen_localK1_factor 𝔫 v)
      (evalGL v (diagEmb δ)) ((reg_of_isTotallyImaginaryElliptic hδ).2 v) (hfS v hv)
  have hsupp_global : Set.Finite {q : DoubleCoset.Quotient (T_A : Set _) (K : Set _) | g_fn q.out ≠ 0} := by
    let e : (∀ v : S, DoubleCoset.Quotient (TL v.1 : Set (GL (Fin 2) (New.LocField v.1)))
          (KL v.1 : Set (GL (Fin 2) (New.LocField v.1)))) →
        DoubleCoset.Quotient (T_A : Set (GL (Fin 2) (New.𝔸f F))) (K : Set (GL (Fin 2) (New.𝔸f F))) :=
      fun x ↦ DoubleCoset.mk T_A K
        (finPlaceProdGL S fun v ↦ if hv : v ∈ S then ((x ⟨v, hv⟩).out : GL (Fin 2) (New.LocField v)) else 1)
    refine ((Set.Finite.pi fun v ↦ hsuppL v.1 v.2).image e).subset fun q hq ↦ ?_
    let x : ∀ v : S, DoubleCoset.Quotient (TL v.1 : Set (GL (Fin 2) (New.LocField v.1)))
        (KL v.1 : Set (GL (Fin 2) (New.LocField v.1))) := fun v ↦ DoubleCoset.mk (TL v.1) (KL v.1) (evalGL v.1 q.out)
    refine ⟨x, fun v _ ↦ ?_, ?_⟩
    · obtain ⟨t, ht, k, hk, h2⟩ := DoubleCoset.mk_out_eq_mul (TL v.1) (KL v.1) (evalGL v.1 q.out)
      have hcomm : t⁻¹ * evalGL v.1 (diagEmb δ) * t = evalGL v.1 (diagEmb δ) := by
        have hc := ht (evalGL v.1 (diagEmb δ)) rfl
        calc t⁻¹ * evalGL v.1 (diagEmb δ) * t = t⁻¹ * (t * evalGL v.1 (diagEmb δ)) := by rw [mul_assoc, hc]
          _ = evalGL v.1 (diagEmb δ) := by group
      have heq_f : fL v.1 (x v).out = fL v.1 (evalGL v.1 q.out) := by
        dsimp only [fL, x]
        rw [h2, show (t * evalGL v.1 q.out * k)⁻¹ * evalGL v.1 (diagEmb δ) * (t * evalGL v.1 q.out * k) =
            k⁻¹ * ((evalGL v.1 q.out)⁻¹ * (t⁻¹ * evalGL v.1 (diagEmb δ) * t) * evalGL v.1 q.out) * k by group,
          hcomm, (hfS v.1 v.2).1 k hk]
      change fL v.1 (x v).out ≠ 0; rw [heq_f]; by_contra h0; apply hq; dsimp only [g_fn, adelicPureTensor]; split_ifs
      · exact Finset.prod_eq_zero v.2 (by simpa [fL, map_mul, map_inv] using h0)
      · rfl
    · rw [← DoubleCoset.out_eq' q]
      exact DoubleCoset.eq.mpr (restrictedFactor_exists_doubleCoset_lift evalGL TL KL T_A K
        (mem_adelicCent_iff δ) (mem_K1_iff_forall_evalAt_factor 𝔫) hreal (S ∪ (hfinK q.out).toFinset)
        (fun v ↦ by
          by_cases hv : v ∈ S
          · obtain ⟨t, ht, k, hk, h2⟩ := DoubleCoset.mk_out_eq_mul (TL v) (KL v) (evalGL v q.out)
            exact ⟨t⁻¹, (TL v).inv_mem ht, k⁻¹, (KL v).inv_mem hk, by
              rw [evalGL_finPlaceProdGL_of_mem hv]; simp only [hv, ↓reduceDIte, x, h2]; group⟩
          · obtain ⟨t, ht, k, hk, h⟩ := hsupp_off q.out hq v hv
            exact ⟨t, ht, k, hk, by rw [evalGL_finPlaceProdGL_of_not_mem hv, h, mul_one]⟩)
        (fun v hv ↦ by
          rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
          exact ⟨by rw [evalGL_finPlaceProdGL_of_not_mem hv.1]; exact (KL v).one_mem, hv.2⟩))
  have hfin_LU : ∀ q, Finite (↥(L.subgroupOf T_A ⊓ (T_A ⊓ K.map (MulAut.conj q).toMonoidHom).subgroupOf T_A) ⧸
      (Z_A.subgroupOf T_A).subgroupOf _) := fun q ↦ by
    have _ := finite_adelicCent_quot_LU hδ 𝔫 q; exact Finite.of_equiv _ (quotSubgroupOfEquiv hLT).symm
  have _ := finite_adelicCent_quot_sup_max hδ 𝔫; have _ := finite_adelicCent_quot_LM hδ 𝔫
  have hf_eval : ∀ a, (∀ v ∉ S, evalGL v a ∈ KL v) → g_fn a = ∏ v ∈ S, fL v (evalGL v a) := fun a ha ↦ by
    have hout : ∀ v ∉ S, evalGL v (a⁻¹ * diagEmb δ * a) ∈ New.localIntGL (Fin 2) v := fun v hv ↦ by
      have ha_int : evalGL v a ∈ New.localIntGL (Fin 2) v := by
        have h1 : evalGL v a ∈ localK1 𝔫 v := ha v hv
        rwa [localK1_eq_localIntGL_of_not_dvd_factor 𝔫 (fun h ↦ hv (hSn v h))] at h1
      rw [map_mul, map_mul, map_inv]
      exact (New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem
        ((New.localIntGL (Fin 2) v).inv_mem ha_int) (by_contra fun h ↦ hv (hSδ v h))) ha_int
    dsimp only [g_fn, adelicPureTensor]; rw [ite_eq_left hout]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [fL, map_mul, map_inv]
  rw [tsum_genDoubleCoset_map_eq diagEmb diagEmb_inj_base K (gl2CenterUnitsIn 𝔫) (elemCentralizer δ)
      (fun t _ z hz ↦ (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ hz t) g_fn hg_rel,
    global_torus_unfold_sum T_A L M Z_A K (adelicCent_comm hδ) hLT hMT hZ (gl2CenterUnitsIn_map_comm 𝔫)
      (adelicCent_inf_conj_le_max δ KL (mem_K1_iff_forall_evalAt_factor 𝔫) (isCompact_localK1_factor 𝔫))
      (finite_adelicCent_quot_fib hδ 𝔫) (finite_adelicCentMax_quot_inf_conj hδ KL (mem_K1_iff_forall_evalAt_factor 𝔫)
        (isOpen_localK1_factor 𝔫) (isCompact_localK1_factor 𝔫) hKae)
      hfin_LU (finite_adelicCent_quot_sup_max hδ 𝔫) (Finite.of_equiv _ (quotSubgroupOfEquiv hLT).symm)
      g_fn hg_T hg_K hsupp_global,
    Nat.card_congr (quotSubgroupOfEquiv hLT)]
  congr 1
  rw [restricted_doubleCoset_sum_factor evalGL TL KL ML T_A K M (mem_adelicCent_iff δ)
    (mem_K1_iff_forall_evalAt_factor 𝔫) (mem_adelicCentMax_iff δ) hreal hfinK (adelicCent_comm hδ) S hMoff
    fL g_fn hg_T hg_K hsupp_off hf_eval hsuppL]
  refine Finset.prod_congr rfl fun v _ ↦ tsum_congr fun q ↦ ?_
  rw [commensIndex_of_le (inf_conj_le_maxCompactSubgroup v (evalGL v (diagEmb δ)) (isCompact_localK1_factor 𝔫 v) q.out)]

/-- **Base adelic-to-local orbital factorization** for `adelicPureTensor S f`. -/
theorem base_orbital_adelicPureTensor_eq_prod {δ : GL (Fin 2) F}
    (hδ : IsTotallyImaginaryElliptic δ) (htr : δ.1.trace ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S) (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (f : ∀ v, GL (Fin 2) (New.LocField v) → ℂ) (hfS : ∀ v ∈ S, IsLocalTestFn (localK1 𝔫 v) (f v))
    (hf_off : ∀ v ∉ S, f v = localSphericalUnit v) :
    ∑' q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer δ)),
        (genStabCard diagEmb (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          adelicPureTensor S f (q.out⁻¹ * diagEmb δ * q.out) =
      baseFactorTau δ 𝔫 * ∏ v ∈ S, ∑' q : DoubleCoset.Quotient
          (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
          (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
          f v (q.out⁻¹ * evalGL v (diagEmb δ) * q.out) :=
  base_orbital_adelicPureTensor_conj_eq_prod hδ htr 𝔫 S hSn hSδ hS2 hSΔ f
    (fun v hv ↦ isLocalConjTestFn_of_isLocalTestFn (isCompact_localK1_factor 𝔫 v) (hfS v hv)) hf_off

/-- **Shifted base adelic-to-local orbital factorization** under local conjugation invariance. -/
theorem base_orbital_shifted_adelicPureTensor_conj_eq_prod {δ : GL (Fin 2) F}
    (hδ : IsTotallyImaginaryElliptic δ) (htr : δ.1.trace ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S) (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (s : (New.𝔸f F)ˣ) (hSs : ∀ v, Valued.v (s.1 v) ≠ 1 → v ∈ S)
    (f : ∀ v, GL (Fin 2) (New.LocField v) → ℂ) (hfS : ∀ v ∈ S, IsLocalConjTestFn (localK1 𝔫 v) (f v))
    (_hf_off : ∀ v ∉ S, f v = localSphericalUnit v) :
    ∑' q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer δ)),
        (genStabCard diagEmb (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          adelicPureTensor S f (scalarGL s⁻¹ * (q.out⁻¹ * diagEmb δ * q.out)) =
      baseFactorTau δ 𝔫 * ∏ v ∈ S, ∑' q : DoubleCoset.Quotient
          (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
          (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
          f v (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (adeleEvalRingHom v).toMonoidHom s)⁻¹ *
            (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) := by
  let sv : ∀ v : New.FinPlace F, (New.LocField v)ˣ := fun v ↦ Units.map (adeleEvalRingHom v).toMonoidHom s
  let f' : ∀ v, GL (Fin 2) (New.LocField v) → ℂ := fun v x ↦
    if v ∈ S then f v (Matrix.GeneralLinearGroup.scalar (Fin 2) (sv v)⁻¹ * x) else localSphericalUnit v x
  have hshift_eq (g : GL (Fin 2) (New.𝔸f F)) : adelicPureTensor S f (scalarGL s⁻¹ * g) = adelicPureTensor S f' g := by
    have heval (v : New.FinPlace F) :
        evalGL v (scalarGL s⁻¹ * g) = Matrix.GeneralLinearGroup.scalar (Fin 2) (sv v)⁻¹ * evalGL v g := by
      rw [map_mul]; congr 1; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [sv, evalGL, scalarGL, Matrix.GeneralLinearGroup.coe_scalar]
    have hiff : (∀ v ∉ S, evalGL v (scalarGL s⁻¹ * g) ∈ New.localIntGL (Fin 2) v) ↔
        (∀ v ∉ S, evalGL v g ∈ New.localIntGL (Fin 2) v) := forall₂_congr fun v hv ↦ by
      have hs1 : Valued.v (s.1 v) = 1 := by_contra fun h ↦ hv (hSs v h)
      have hsv : Valued.v (((sv v)⁻¹ : (New.LocField v)ˣ) : New.LocField v) = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, show (sv v : New.LocField v) = s.1 v from rfl, hs1, inv_one]
      rw [heval v]
      exact (New.localIntGL (Fin 2) v).mul_mem_cancel_left (scalar_mem_localIntGL_of_val_eq_one_base v hsv)
    simp only [adelicPureTensor, hiff]; split_ifs
    · exact Finset.prod_congr rfl fun v hv ↦ by rw [heval v]; simp only [f', hv, ↓reduceIte]
    · rfl
  simp_rw [hshift_eq]
  rw [base_orbital_adelicPureTensor_conj_eq_prod hδ htr 𝔫 S hSn hSδ hS2 hSΔ f'
    (fun v hv ↦ by
      have heq : f' v = fun x ↦ f v (Matrix.GeneralLinearGroup.scalar (Fin 2) (sv v)⁻¹ * x) := funext fun x ↦ ite_eq_left hv
      rw [heq]; exact isLocalConjTestFn_shift_scalar (hfS v hv) (sv v)⁻¹)
    (fun v hv ↦ funext fun x ↦ ite_eq_right hv)]
  refine congrArg (baseFactorTau δ 𝔫 * ·) (Finset.prod_congr rfl fun v hv ↦ tsum_congr fun q ↦ ?_)
  simp only [f', hv, ↓reduceIte, sv]

/-- **Shifted base adelic-to-local orbital factorization** for `g ↦ adelicPureTensor S f (scalarGL s⁻¹ * g)`. -/
theorem base_orbital_shifted_adelicPureTensor_eq_prod {δ : GL (Fin 2) F}
    (hδ : IsTotallyImaginaryElliptic δ) (htr : δ.1.trace ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S) (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (s : (New.𝔸f F)ˣ) (hSs : ∀ v, Valued.v (s.1 v) ≠ 1 → v ∈ S)
    (f : ∀ v, GL (Fin 2) (New.LocField v) → ℂ) (hfS : ∀ v ∈ S, IsLocalTestFn (localK1 𝔫 v) (f v))
    (hf_off : ∀ v ∉ S, f v = localSphericalUnit v) :
    ∑' q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer δ)),
        (genStabCard diagEmb (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          adelicPureTensor S f (scalarGL s⁻¹ * (q.out⁻¹ * diagEmb δ * q.out)) =
      baseFactorTau δ 𝔫 * ∏ v ∈ S, ∑' q : DoubleCoset.Quotient
          (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
          (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
          f v (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (adeleEvalRingHom v).toMonoidHom s)⁻¹ *
            (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) :=
  base_orbital_shifted_adelicPureTensor_conj_eq_prod hδ htr 𝔫 S hSn hSδ hS2 hSΔ s hSs f
    (fun v hv ↦ isLocalConjTestFn_of_isLocalTestFn (isCompact_localK1_factor 𝔫 v) (hfS v hv)) hf_off

end TotallyReal
end BaseFactor
end Lib.HilbertGalois
