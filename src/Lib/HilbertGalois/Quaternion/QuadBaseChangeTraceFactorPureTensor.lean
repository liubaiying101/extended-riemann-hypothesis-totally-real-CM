module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLevel
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
public import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Mathlib.Tactic.Lemma

/-!
# Adelic pure-tensor test functions and `quadRamK1Avg` factorization

* `evalGL`, `gl2_adele_ext`, `evalGL_singlePlaceGL_self`, `evalGL_singlePlaceGL_ne`,
  `finPlaceProdGL`: local evaluation and finite-place product construction in `GL₂(𝔸_K^f)`.
* `adelicPureTensor`: pure-tensor adelic function `∏_{v ∈ S} f_v(g_v) · ∏_{v ∉ S} 1_{GL₂(𝓞_v)}(g_v)`.
* `quadRamK1Avg_pureTensor`: factors `quadRamK1Avg F d 𝔫` on a pure tensor into local `localKAvg`
  averages at every ramified place `v ∈ quadRamSet F d`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section EvalAndProd

variable {K : Type} [Field K] [NumberField K]

/-- Local evaluation homomorphism `GL₂(𝔸_K^f) →* GL₂(K_v)`. -/
def evalGL (v : New.FinPlace K) : GL (Fin 2) (New.𝔸f K) →* GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.map (adeleEvalRingHom v)

lemma gl2_adele_ext {g₁ g₂ : GL (Fin 2) (New.𝔸f K)} (h : ∀ v, evalGL v g₁ = evalGL v g₂) :
    g₁ = g₂ :=
  Units.ext (Matrix.ext fun i j ↦ Subtype.ext (funext fun v ↦
    congrArg (fun M : GL (Fin 2) (New.LocField v) ↦ M.1 i j) (h v)))

lemma evalGL_singlePlaceGL_self (v : New.FinPlace K) (g : GL (Fin 2) (New.LocField v)) :
    evalGL v (singlePlaceGL v g) = g :=
  Units.ext (Matrix.ext fun i j ↦ singlePlaceGL_apply_self v g i j)

lemma evalGL_singlePlaceGL_ne {u v : New.FinPlace K} (h : u ≠ v)
    (g : GL (Fin 2) (New.LocField v)) : evalGL u (singlePlaceGL v g) = 1 :=
  Units.ext (Matrix.ext fun i j ↦ by
    change ((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) : Matrix (Fin 2) (Fin 2) (New.𝔸f K)) i j u =
      (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j
    rw [singlePlaceGL_apply_ne v g i j h, Matrix.one_apply])

lemma singlePlaceGL_comm {u v : New.FinPlace K} (h : u ≠ v)
    (a : GL (Fin 2) (New.LocField u)) (b : GL (Fin 2) (New.LocField v)) :
    singlePlaceGL u a * singlePlaceGL v b = singlePlaceGL v b * singlePlaceGL u a := by
  apply gl2_adele_ext; intro w
  rw [map_mul, map_mul]
  by_cases hwu : w = u
  · subst hwu; rw [evalGL_singlePlaceGL_self, evalGL_singlePlaceGL_ne h, mul_one, one_mul]
  · by_cases hwv : w = v
    · subst hwv; rw [evalGL_singlePlaceGL_self, evalGL_singlePlaceGL_ne (Ne.symm h), mul_one, one_mul]
    · rw [evalGL_singlePlaceGL_ne hwu, evalGL_singlePlaceGL_ne hwv]

lemma singlePlaceGL_comm_pairwise (S : Finset (New.FinPlace K))
    (g : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v)) :
    (S : Set (New.FinPlace K)).Pairwise (Function.onFun Commute fun v ↦ singlePlaceGL v (g v)) :=
  fun _ _ _ _ huv ↦ singlePlaceGL_comm huv _ _

/-- Product of `singlePlaceGL v (g v)` over a finite set `S` of finite places. -/
def finPlaceProdGL (S : Finset (New.FinPlace K))
    (g : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.𝔸f K) :=
  S.noncommProd (fun v ↦ singlePlaceGL v (g v)) (singlePlaceGL_comm_pairwise S g)

lemma evalGL_finPlaceProdGL_of_not_mem {S : Finset (New.FinPlace K)} {v : New.FinPlace K}
    (hv : v ∉ S) (g : ∀ u : New.FinPlace K, GL (Fin 2) (New.LocField u)) :
    evalGL v (finPlaceProdGL S g) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp only [finPlaceProdGL, Finset.noncommProd_empty, map_one]
  | insert a s ha ih =>
    have hva : v ≠ a := fun h ↦ hv (h ▸ Finset.mem_insert_self a s)
    have hvs : v ∉ s := fun h ↦ hv (Finset.mem_insert_of_mem h)
    have hstep : finPlaceProdGL (insert a s) g = singlePlaceGL a (g a) * finPlaceProdGL s g :=
      Finset.noncommProd_insert_of_notMem s a (fun u ↦ singlePlaceGL u (g u))
        (singlePlaceGL_comm_pairwise (insert a s) g) ha
    rw [hstep, map_mul, evalGL_singlePlaceGL_ne hva, one_mul]
    exact ih hvs

lemma evalGL_finPlaceProdGL_of_mem {S : Finset (New.FinPlace K)} {v : New.FinPlace K} (hv : v ∈ S)
    (g : ∀ u : New.FinPlace K, GL (Fin 2) (New.LocField u)) :
    evalGL v (finPlaceProdGL S g) = g v := by
  induction S using Finset.induction_on with
  | empty => exact absurd hv (Finset.notMem_empty v)
  | insert a s ha ih =>
    have hstep : finPlaceProdGL (insert a s) g = singlePlaceGL a (g a) * finPlaceProdGL s g :=
      Finset.noncommProd_insert_of_notMem s a (fun u ↦ singlePlaceGL u (g u))
        (singlePlaceGL_comm_pairwise (insert a s) g) ha
    rw [hstep, map_mul]
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · rw [evalGL_singlePlaceGL_self, evalGL_finPlaceProdGL_of_not_mem ha, mul_one]
    · have hva : v ≠ a := fun h ↦ ha (h ▸ hvs)
      rw [evalGL_singlePlaceGL_ne hva, one_mul]; exact ih hvs

lemma finPlaceProdGL_mul (S : Finset (New.FinPlace K))
    (g₁ g₂ : ∀ u : New.FinPlace K, GL (Fin 2) (New.LocField u)) :
    finPlaceProdGL S g₁ * finPlaceProdGL S g₂ = finPlaceProdGL S (fun u ↦ g₁ u * g₂ u) := by
  apply gl2_adele_ext; intro v
  rw [map_mul]
  by_cases hv : v ∈ S
  · simp only [evalGL_finPlaceProdGL_of_mem hv]
  · simp only [evalGL_finPlaceProdGL_of_not_mem hv, mul_one]

lemma finPlaceProdGL_inv (S : Finset (New.FinPlace K))
    (g : ∀ u : New.FinPlace K, GL (Fin 2) (New.LocField u)) :
    (finPlaceProdGL S g)⁻¹ = finPlaceProdGL S (fun u ↦ (g u)⁻¹) := by
  apply gl2_adele_ext; intro v
  rw [map_inv]
  by_cases hv : v ∈ S
  · simp only [evalGL_finPlaceProdGL_of_mem hv]
  · simp only [evalGL_finPlaceProdGL_of_not_mem hv, inv_one]

lemma finPlaceProdGL_mem_K1_iff (𝔫 : (Ideal (𝓞 K))⁰) (S : Finset (New.FinPlace K))
    (g : ∀ u : New.FinPlace K, GL (Fin 2) (New.LocField u)) :
    finPlaceProdGL S g ∈ K1 𝔫 ↔ ∀ v ∈ S, g v ∈ localK1 𝔫 v := by
  rw [mem_K1_iff_forall_evalAt_factor]
  constructor
  · intro h v hv; have := h v; change evalGL v _ ∈ _ at this; rwa [evalGL_finPlaceProdGL_of_mem hv] at this
  · intro h v
    change evalGL v _ ∈ _
    by_cases hv : v ∈ S
    · rw [evalGL_finPlaceProdGL_of_mem hv]; exact h v hv
    · rw [evalGL_finPlaceProdGL_of_not_mem hv]; exact (localK1 𝔫 v).one_mem

lemma evalGL_mem_localIntGL_of_mem_K1 {𝔫 : (Ideal (𝓞 K))⁰} {g : GL (Fin 2) (New.𝔸f K)}
    (hg : g ∈ K1 𝔫) (v : New.FinPlace K) : evalGL v g ∈ New.localIntGL (Fin 2) v :=
  ((mem_localK1_iff_factor 𝔫 v (evalGL v g)).mp ((mem_K1_iff_forall_evalAt_factor 𝔫 g).mp hg v)).1

/-- Pure-tensor adelic function `∏_{v ∈ S} f_v(g_v) · ∏_{v ∉ S} 1_{GL₂(𝓞_v)}(g_v)`. -/
def adelicPureTensor (S : Finset (New.FinPlace K))
    (f : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.𝔸f K)) : ℂ :=
  if ∀ v ∉ S, evalGL v g ∈ New.localIntGL (Fin 2) v then
    ∏ v ∈ S, f v (evalGL v g)
  else 0

lemma adelicPureTensor_expand_finset {S S' : Finset (New.FinPlace K)} (hSS' : S ⊆ S')
    {f : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ}
    (hf : ∀ v ∉ S, f v = localSphericalUnit v) (g : GL (Fin 2) (New.𝔸f K)) :
    adelicPureTensor S f g = adelicPureTensor S' f g := by
  unfold adelicPureTensor
  split_ifs with hS hS' hS'
  · rw [← Finset.prod_sdiff hSS']
    have h1 : ∏ v ∈ S' \ S, f v (evalGL v g) = 1 := Finset.prod_eq_one fun v hv ↦ by
      rw [hf v (Finset.mem_sdiff.mp hv).2, localSphericalUnit]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hS v (Finset.mem_sdiff.mp hv).2) h
    rw [h1, one_mul]
  · exact absurd (fun v hv ↦ hS v fun hvS ↦ hv (hSS' hvS)) hS'
  · push Not at hS
    obtain ⟨v₀, hv₀S, hv₀K⟩ := hS
    have hv₀S' : v₀ ∈ S' := by_contra fun h ↦ hv₀K (hS' v₀ h)
    symm; refine Finset.prod_eq_zero hv₀S' ?_
    rw [hf v₀ hv₀S, localSphericalUnit]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hv₀K
  · rfl

lemma localRamBaseSubgroup_le_localIntGL (v : New.FinPlace K) :
    localRamBaseSubgroup v ≤ New.localIntGL (Fin 2) v := by
  rintro _ ⟨M, -, rfl⟩
  exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).2, fun i j ↦ (M⁻¹.1 i j).2⟩

end EvalAndProd

section RamK1AvgPureTensor

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Equivalence between `K₁(𝔫) ⧸ K_ram` and `∏_{v ∈ R} (GL₂(𝓞_v) ⧸ K_ram_v)` when `∀ v ∈ R, v ∤ 𝔫`. -/
def quadRamK1QuotEquiv (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hcop : ∀ v ∈ quadRamSet F d, ¬ v.asIdeal ∣ 𝔫.1) :
    let R := (quadRamSet_finite F d).toFinset
    (K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) ≃
      ∀ v : R, (New.localIntGL (Fin 2) v.1 ⧸
        (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)) := by
  intro R
  let K_𝔫 := K1 𝔫
  let K_ram := quadRamBaseSubgroup F d 𝔫
  have hmem_ram_iff (g : K_𝔫) : g ∈ K_ram.subgroupOf K_𝔫 ↔
      ∀ v : R, evalGL v.1 g.1 ∈ localRamBaseSubgroup v.1 := by
    change g.1 ∈ K_ram ↔ _
    simp only [K_ram, quadRamBaseSubgroup, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
    exact ⟨fun h ⟨v, hv⟩ ↦ h.2 v ((quadRamSet_finite F d).mem_toFinset.mp hv),
      fun h ↦ ⟨g.2, fun v hv ↦ h ⟨v, (quadRamSet_finite F d).mem_toFinset.mpr hv⟩⟩⟩
  let toFun : (K_𝔫 ⧸ K_ram.subgroupOf K_𝔫) →
      ∀ v : R, (New.localIntGL (Fin 2) v.1 ⧸
        (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)) :=
    Quotient.lift
      (fun g v ↦ QuotientGroup.mk ⟨evalGL v.1 g.1, evalGL_mem_localIntGL_of_mem_K1 g.2 v.1⟩)
      fun a b hab ↦ funext fun v ↦ QuotientGroup.eq.mpr (by
        have h1 : a⁻¹ * b ∈ K_ram.subgroupOf K_𝔫 := QuotientGroup.leftRel_apply.mp hab
        have hv := (hmem_ram_iff (a⁻¹ * b)).mp h1 v
        show ((evalGL v.1 a.1)⁻¹ * evalGL v.1 b.1) ∈ localRamBaseSubgroup v.1
        rw [← map_inv, ← map_mul]; exact hv)
  let invFun : (∀ v : R, (New.localIntGL (Fin 2) v.1 ⧸
        (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1))) →
      (K_𝔫 ⧸ K_ram.subgroupOf K_𝔫) := fun t ↦
    let loc : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) :=
      fun v ↦ if hv : v ∈ R then (t ⟨v, hv⟩).out.1 else 1
    let g := finPlaceProdGL R loc
    have hg : g ∈ K_𝔫 := (finPlaceProdGL_mem_K1_iff 𝔫 R loc).mpr fun v hv ↦ by
      rw [localK1_eq_localIntGL_of_not_dvd_factor 𝔫
        (hcop v ((quadRamSet_finite F d).mem_toFinset.mp hv))]
      dsimp only [loc]
      simp only [hv, ↓reduceDIte]
      exact (t ⟨v, hv⟩).out.2
    QuotientGroup.mk ⟨g, hg⟩
  refine ⟨toFun, invFun, fun q ↦ ?_, fun t ↦ funext fun v ↦ ?_⟩
  · induction q using Quotient.inductionOn' with | h a =>
    apply QuotientGroup.eq.mpr
    rw [hmem_ram_iff]
    intro v
    let t := toFun (QuotientGroup.mk a)
    let loc : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u) :=
      fun u ↦ if hu : u ∈ R then (t ⟨u, hu⟩).out.1 else 1
    change evalGL v.1 ((finPlaceProdGL R loc)⁻¹ * a.1) ∈ localRamBaseSubgroup v.1
    rw [map_mul, map_inv, evalGL_finPlaceProdGL_of_mem v.2]
    dsimp only [loc]
    simp only [v.2, ↓reduceDIte]
    change (t v).out.1⁻¹ * evalGL v.1 a.1 ∈ localRamBaseSubgroup v.1
    have hq : QuotientGroup.mk (s := (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1))
        (t v).out =
        QuotientGroup.mk ⟨evalGL v.1 a.1, evalGL_mem_localIntGL_of_mem_K1 a.2 v.1⟩ :=
      QuotientGroup.out_eq' _
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
  · dsimp only [invFun, toFun]
    rw [← QuotientGroup.out_eq' (t v)]
    apply QuotientGroup.eq.mpr
    let loc : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u) :=
      fun u ↦ if hu : u ∈ R then (t ⟨u, hu⟩).out.1 else 1
    change ((evalGL v.1 (finPlaceProdGL R loc))⁻¹ * (t v).out.1) ∈ localRamBaseSubgroup v.1
    rw [evalGL_finPlaceProdGL_of_mem v.2]
    dsimp only [loc]
    simp only [v.2, ↓reduceDIte]
    change (t v).out.1⁻¹ * (t v).out.1 ∈ localRamBaseSubgroup v.1
    rw [inv_mul_cancel]
    exact (localRamBaseSubgroup v.1).one_mem

lemma quadRamK1QuotEquiv_apply (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hcop : ∀ v ∈ quadRamSet F d, ¬ v.asIdeal ∣ 𝔫.1)
    (g : K1 𝔫) (v : (quadRamSet_finite F d).toFinset) :
    quadRamK1QuotEquiv F d 𝔫 hcop (QuotientGroup.mk g) v =
      QuotientGroup.mk ⟨evalGL v.1 g.1, evalGL_mem_localIntGL_of_mem_K1 g.2 v.1⟩ := rfl

/-- On a pure-tensor test function `φ = ∏_v f_v` supported on `S ⊇ R` with `∀ v ∈ R, v ∤ 𝔫`,
`quadRamK1Avg F d 𝔫 φ` replaces `f_v` by `localKAvg v (localRamBaseSubgroup v) (f_v)` at `v ∈ R`. -/
theorem quadRamK1Avg_pureTensor (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hcop : ∀ v ∈ quadRamSet F d, ¬ v.asIdeal ∣ 𝔫.1)
    {S : Finset (New.FinPlace F)} (hRS : (quadRamSet_finite F d).toFinset ⊆ S)
    {f : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) → ℂ}
    (hf_ram : ∀ v ∈ quadRamSet F d, ∀ k ∈ localRamBaseSubgroup v, ∀ x,
      f v (k * x) = f v x ∧ f v (x * k) = f v x)
    (hf_other : ∀ v ∈ S, v ∉ quadRamSet F d → ∀ k ∈ localK1 𝔫 v, ∀ x,
      f v (k * x) = f v x ∧ f v (x * k) = f v x)
    (g : GL (Fin 2) (New.𝔸f F)) :
    quadRamK1Avg F d 𝔫 (adelicPureTensor S f) g =
      adelicPureTensor S
        (fun v ↦ if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f v) else f v) g := by
  let R := (quadRamSet_finite F d).toFinset
  let e := quadRamK1QuotEquiv F d 𝔫 hcop
  have _ : Finite (K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) :=
    finite_K1_quot_quadRamBase F d 𝔫
  let Q : R → Type := fun u ↦ New.localIntGL (Fin 2) u.1 ⧸
    (localRamBaseSubgroup u.1).subgroupOf (New.localIntGL (Fin 2) u.1)
  have _ : Finite (∀ v : R, Q v) := Finite.of_equiv _ e
  have hfin_v (v : R) : Finite (Q v) :=
    Finite.of_injective (β := ∀ u : R, Q u)
      (fun x : Q v ↦ Function.update (β := Q) (fun u ↦ (QuotientGroup.mk 1 : Q u)) v x)
      fun a b h ↦ by simpa using congrFun h v
  let _ (v : R) : Fintype (New.localIntGL (Fin 2) v.1 ⧸
      (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)) := Fintype.ofFinite _
  unfold quadRamK1Avg adelicPureTensor
  by_cases hg_out : ∀ v ∉ S, evalGL v g ∈ New.localIntGL (Fin 2) v
  · rw [ite_eq_left hg_out]
    have hconj_out (k : K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) :
        ∀ v ∉ S, evalGL v (k.out.1⁻¹ * g * k.out.1) ∈ New.localIntGL (Fin 2) v := fun v hv ↦ by
      rw [map_mul, map_mul, map_inv]
      have hk := evalGL_mem_localIntGL_of_mem_K1 k.out.2 v
      exact (New.localIntGL (Fin 2) v).mul_mem
        ((New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).inv_mem hk) (hg_out v hv)) hk
    have hterm (k : K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) :
        (if ∀ v ∉ S, evalGL v (k.out.1⁻¹ * g * k.out.1) ∈ New.localIntGL (Fin 2) v then
          ∏ v ∈ S, f v (evalGL v (k.out.1⁻¹ * g * k.out.1)) else 0) =
        (∏ v ∈ S \ R, f v (evalGL v g)) *
          ∏ v : R, f v.1 ((e k v).out.1⁻¹ * evalGL v.1 g * (e k v).out.1) := by
      rw [ite_eq_left (hconj_out k)]
      rw [← Finset.prod_sdiff hRS]
      congr 1
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvS := (Finset.mem_sdiff.mp hv).1
        have hvR : v ∉ quadRamSet F d := fun h ↦
          (Finset.mem_sdiff.mp hv).2 ((quadRamSet_finite F d).mem_toFinset.mpr h)
        have hk : evalGL v k.out.1 ∈ localK1 𝔫 v := (mem_K1_iff_forall_evalAt_factor 𝔫 k.out.1).mp k.out.2 v
        rw [map_mul, map_mul, map_inv,
          (hf_other v hvS hvR _ hk _).2, (hf_other v hvS hvR _ ((localK1 𝔫 v).inv_mem hk) _).1]
      · rw [← Finset.prod_attach R]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hk_mk : QuotientGroup.mk k.out = k := QuotientGroup.out_eq' k
        have hq : QuotientGroup.mk (s := (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1))
            (e k v).out =
            QuotientGroup.mk ⟨evalGL v.1 k.out.1, evalGL_mem_localIntGL_of_mem_K1 k.out.2 v.1⟩ := by
          conv_lhs => rw [QuotientGroup.out_eq', ← hk_mk]
          exact quadRamK1QuotEquiv_apply F d 𝔫 hcop k.out v
        have hr : (e k v).out.1⁻¹ * evalGL v.1 k.out.1 ∈ localRamBaseSubgroup v.1 :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
        let r := (e k v).out.1⁻¹ * evalGL v.1 k.out.1
        have hkeq : evalGL v.1 (k.out.1⁻¹ * g * k.out.1) =
            r⁻¹ * ((e k v).out.1⁻¹ * evalGL v.1 g * (e k v).out.1) * r := by
          rw [map_mul, map_mul, map_inv]; dsimp only [r]; group
        have hvR : v.1 ∈ quadRamSet F d := (quadRamSet_finite F d).mem_toFinset.mp v.2
        rw [hkeq, (hf_ram v.1 hvR r hr _).2,
          (hf_ram v.1 hvR r⁻¹ ((localRamBaseSubgroup v.1).inv_mem hr) _).1]
    rw [tsum_congr hterm, tsum_mul_left]
    have hcard : ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ) =
        ∏ v : R, (Nat.card (New.localIntGL (Fin 2) v.1 ⧸
          (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)) : ℂ) := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr e, Nat.card_pi, Nat.cast_prod]
    rw [hcard, ← Finset.prod_sdiff hRS]
    have hprod_other : ∏ v ∈ S \ R, (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f v) else f v) (evalGL v g) =
        ∏ v ∈ S \ R, f v (evalGL v g) := Finset.prod_congr rfl fun v hv ↦ by
      have hvR : v ∉ quadRamSet F d := fun h ↦ (Finset.mem_sdiff.mp hv).2 ((quadRamSet_finite F d).mem_toFinset.mpr h)
      simp only [hvR, ↓reduceIte]
    have hprod_ram : ∏ v ∈ R, (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f v) else f v) (evalGL v g) =
        (∏ v : R, (Nat.card (New.localIntGL (Fin 2) v.1 ⧸
          (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)) : ℂ))⁻¹ *
        ∑' t : ∀ v : R, (New.localIntGL (Fin 2) v.1 ⧸
          (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)),
          ∏ v : R, f v.1 ((t v).out.1⁻¹ * evalGL v.1 g * (t v).out.1) := by
      rw [← Finset.prod_attach R]
      have hsub : ∏ v : R, (if v.1 ∈ quadRamSet F d then localKAvg v.1 (localRamBaseSubgroup v.1) (f v.1) else f v.1) (evalGL v.1 g) =
          (∏ v : R, (Nat.card (New.localIntGL (Fin 2) v.1 ⧸
            (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)) : ℂ)⁻¹) *
          ∏ v : R, ∑ k : (New.localIntGL (Fin 2) v.1 ⧸
            (localRamBaseSubgroup v.1).subgroupOf (New.localIntGL (Fin 2) v.1)),
            f v.1 (k.out.1⁻¹ * evalGL v.1 g * k.out.1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hvR : v.1 ∈ quadRamSet F d := (quadRamSet_finite F d).mem_toFinset.mp v.2
        simp only [hvR, ↓reduceIte, localKAvg, tsum_fintype]
      rw [← Finset.univ_eq_attach, hsub, Finset.prod_inv_distrib, Fintype.prod_sum]
      congr 1
      exact (tsum_fintype _).symm
    rw [hprod_other, hprod_ram, Equiv.tsum_eq e (fun t ↦ ∏ v : R, f v.1 ((t v).out.1⁻¹ * evalGL v.1 g * (t v).out.1))]
    ring
  · rw [ite_eq_right hg_out]
    have hzero (k : K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) :
        ¬ ∀ v ∉ S, evalGL v (k.out.1⁻¹ * g * k.out.1) ∈ New.localIntGL (Fin 2) v := fun h ↦ hg_out fun v hv ↦ by
      have hk := evalGL_mem_localIntGL_of_mem_K1 k.out.2 v
      have h1 := h v hv
      rw [map_mul, map_mul, map_inv] at h1
      have h2 := (New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem hk h1)
        ((New.localIntGL (Fin 2) v).inv_mem hk)
      rwa [show evalGL v k.out.1 * ((evalGL v k.out.1)⁻¹ * evalGL v g * evalGL v k.out.1) *
        (evalGL v k.out.1)⁻¹ = evalGL v g by group] at h2
    rw [tsum_congr fun k ↦ ite_eq_right (hzero k), tsum_zero, mul_zero]

end RamK1AvgPureTensor

end Lib.HilbertGalois
