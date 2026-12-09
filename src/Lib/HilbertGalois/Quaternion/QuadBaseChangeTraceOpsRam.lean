module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLoc
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Mathlib.Tactic.Lemma

/-!
# Global ramified test functions and disjoint pure-tensor convolution

Provides `singlePlaceFn`, `gl2Conv_pureTensorGL2_disjoint`, `ramNormCoeff`, `ramHeckePowTestFn`,
`gl2Conv_ramHeckePowTestFn_add`, and `gl2ConvOp_ramUnit_eq_self_of_K1`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

section DisjointPureTensor

variable {K : Type} [Field K] [NumberField K]

/-- Place-indexed family putting `φ` at `v` and `0` elsewhere. -/
def singlePlaceFn (v : New.FinPlace K) (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (u : New.FinPlace K) : GL (Fin 2) (New.LocField u) → ℂ :=
  if h : u = v then h ▸ φ else fun _ ↦ 0

lemma singlePlaceFn_self (v : New.FinPlace K) (φ : GL (Fin 2) (New.LocField v) → ℂ) :
    singlePlaceFn v φ v = φ :=
  dite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma gl2Conv_pureTensorGL2_disjoint
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))}
    {K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v))}
    (hL : ∀ g, g ∈ L ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v)
    {S₁ S₂ : Finset (New.FinPlace K)} (hdisj : Disjoint S₁ S₂)
    {f₁ f₂ : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ}
    (hf₁ : ∀ v ∈ S₁, IsLocalTestFn (K_loc v) (f₁ v))
    (hf₂ : ∀ v ∈ S₂, IsLocalTestFn (K_loc v) (f₂ v)) :
    gl2Conv L (pureTensorGL2 K_loc S₁ f₁) (pureTensorGL2 K_loc S₂ f₂) =
      pureTensorGL2 K_loc (S₁ ∪ S₂) (fun v ↦ if v ∈ S₁ then f₁ v else f₂ v) := by
  let g₁ : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ :=
    fun v ↦ if v ∈ S₁ then f₁ v else fun x ↦ if x ∈ K_loc v then 1 else 0
  let g₂ : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ :=
    fun v ↦ if v ∈ S₂ then f₂ v else fun x ↦ if x ∈ K_loc v then 1 else 0
  have h1 : pureTensorGL2 K_loc S₁ f₁ = pureTensorGL2 K_loc (S₁ ∪ S₂) g₁ := by
    rw [show pureTensorGL2 K_loc S₁ f₁ = pureTensorGL2 K_loc S₁ g₁ from by
      ext x; simp only [pureTensorGL2]; split_ifs
      · exact Finset.prod_congr rfl fun v hv ↦ by simp [g₁, hv]
      · rfl]
    exact (pureTensorGL2_mono K_loc Finset.subset_union_left g₁ fun v _ hv x ↦ by simp [g₁, hv]).symm
  have h2 : pureTensorGL2 K_loc S₂ f₂ = pureTensorGL2 K_loc (S₁ ∪ S₂) g₂ := by
    rw [show pureTensorGL2 K_loc S₂ f₂ = pureTensorGL2 K_loc S₂ g₂ from by
      ext x; simp only [pureTensorGL2]; split_ifs
      · exact Finset.prod_congr rfl fun v hv ↦ by simp [g₂, hv]
      · rfl]
    exact (pureTensorGL2_mono K_loc Finset.subset_union_right g₂ fun v _ hv x ↦ by simp [g₂, hv]).symm
  have hg₁ : ∀ v ∈ S₁ ∪ S₂, IsLocalTestFn (K_loc v) (g₁ v) := fun v _ ↦ by
    dsimp only [g₁]; split_ifs with hv
    · exact hf₁ v hv
    · exact isLocalTestFn_localUnit v (K_loc v)
  have hg₂ : ∀ v ∈ S₁ ∪ S₂, IsLocalTestFn (K_loc v) (g₂ v) := fun v _ ↦ by
    dsimp only [g₂]; split_ifs with hv
    · exact hf₂ v hv
    · exact isLocalTestFn_localUnit v (K_loc v)
  rw [h1, h2, gl2Conv_pureTensorGL2 hL (S₁ ∪ S₂) hg₁ hg₂]
  ext x; simp only [pureTensorGL2]
  split_ifs with hx
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    by_cases hv1 : v ∈ S₁
    · have hv2 : v ∉ S₂ := Finset.disjoint_left.mp hdisj hv1
      simp only [g₁, g₂, hv1, hv2, ↓reduceIte]
      exact congrFun (localConv_unit_right (hf₁ v hv1)) _
    · have hv2 : v ∈ S₂ := (Finset.mem_union.mp hv).resolve_left hv1
      simp only [g₁, g₂, hv1, hv2, ↓reduceIte]
      exact congrFun (localConv_unit_left (hf₂ v hv2)) _
  · rfl

lemma gl2Conv_pureTensorGL2_disjoint_comm
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))}
    {K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v))}
    (hL : ∀ g, g ∈ L ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v)
    {S₁ S₂ : Finset (New.FinPlace K)} (hdisj : Disjoint S₁ S₂)
    {f₁ f₂ : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ}
    (hf₁ : ∀ v ∈ S₁, IsLocalTestFn (K_loc v) (f₁ v))
    (hf₂ : ∀ v ∈ S₂, IsLocalTestFn (K_loc v) (f₂ v)) :
    gl2Conv L (pureTensorGL2 K_loc S₁ f₁) (pureTensorGL2 K_loc S₂ f₂) =
      gl2Conv L (pureTensorGL2 K_loc S₂ f₂) (pureTensorGL2 K_loc S₁ f₁) := by
  rw [gl2Conv_pureTensorGL2_disjoint hL hdisj hf₁ hf₂,
    gl2Conv_pureTensorGL2_disjoint hL hdisj.symm hf₂ hf₁]
  ext x; simp only [pureTensorGL2, Finset.union_comm S₂ S₁]
  split_ifs with hx
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    by_cases hv1 : v ∈ S₁
    · have hv2 : v ∉ S₂ := Finset.disjoint_left.mp hdisj hv1
      simp [hv1, hv2]
    · have hv2 : v ∈ S₂ := (Finset.mem_union.mp hv).resolve_left hv1
      simp [hv1, hv2]
  · rfl

end DisjointPureTensor

section RamGlobal

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Haar normalization factor `[GL₂(𝓞_v) : localRamBaseSubgroup v]⁻¹`. -/
def ramNormCoeff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) : ℂ :=
  (Nat.card (New.localIntGL (Fin 2) v ⧸
    (localRamBaseSubgroup v).subgroupOf (New.localIntGL (Fin 2) v)) : ℂ)⁻¹

/-- Global test function on `GL₂(𝔸_F^f)` at a ramified place `w ∣ v` corresponding to
`localRamHeckeTPow n`, normalized by `[K_v : K_ram]⁻¹`. -/
def ramHeckePowTestFn (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) (n : ℕ) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  ramNormCoeff (w.below F) •
    pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {w.below F}
      (singlePlaceFn (w.below F) (localRamHeckeTPow F d w hwσ n))

lemma isGL2TestFn_ramHeckePowTestFn {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ n) := by
  have hv_ram : w.below F ∈ quadRamSet F d := ⟨w, rfl, hram⟩
  have hloc : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
    simp [localQuadRamSubgroup, hv_ram]
  have hpt := isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
    {w.below F} (f := singlePlaceFn (w.below F) (localRamHeckeTPow F d w hwσ n)) (fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu, singlePlaceFn_self, hloc]
      exact isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram n)
  exact ⟨fun u hu g ↦ by simp only [ramHeckePowTestFn, Pi.smul_apply, smul_eq_mul, hpt.1 u hu g],
    fun u hu g ↦ by simp only [ramHeckePowTestFn, Pi.smul_apply, smul_eq_mul, hpt.2.1 u hu g],
    hpt.2.2.subset fun q hq ↦ right_ne_zero_of_mul hq⟩

lemma gl2Conv_ramHeckePowTestFn_add {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (m n : ℕ) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫)
        (ramHeckePowTestFn F d 𝔫 w hwσ m) (ramHeckePowTestFn F d 𝔫 w hwσ n) =
      ramHeckePowTestFn F d 𝔫 w hwσ (m + n) := by
  have hv_ram : w.below F ∈ quadRamSet F d := ⟨w, rfl, hram⟩
  have hloc : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
    simp [localQuadRamSubgroup, hv_ram]
  have hsmul (c₁ c₂ : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.𝔸f F) → ℂ) :
      gl2Conv (quadRamBaseSubgroup F d 𝔫) (c₁ • φ₁) (c₂ • φ₂) =
        (c₁ * c₂) • gl2Conv (quadRamBaseSubgroup F d 𝔫) φ₁ φ₂ := by
    ext g; simp only [gl2Conv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun q ↦ by ring
  rw [ramHeckePowTestFn, ramHeckePowTestFn, hsmul,
    gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) {w.below F}
      (fun u hu ↦ by
        rw [Finset.mem_singleton.mp hu, singlePlaceFn_self, hloc]
        exact isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram m)
      (fun u hu ↦ by
        rw [Finset.mem_singleton.mp hu, singlePlaceFn_self, hloc]
        exact isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram n)]
  ext g
  simp only [ramHeckePowTestFn, Pi.smul_apply, smul_eq_mul, pureTensorGL2, Finset.prod_singleton,
    singlePlaceFn_self, hloc]
  split_ifs with hg
  · rw [mul_assoc]
    congr 1
    exact congrFun (localConvNorm_localRamHeckeTPow_add hd hd8 hσ w hwσ hram m n) _
  · simp

lemma ram_fiber_tsum {d : ℕ} (w : New.FinPlace (quadExtField F d))
    {U : Subgroup (GL (Fin 2) (New.LocField (w.below F)))}
    (hKU : localRamBaseSubgroup (w.below F) ≤ U)
    (hU_open : IsOpen (U : Set (GL (Fin 2) (New.LocField (w.below F))))) (hfin_U : Finite (U ⧸ (localRamBaseSubgroup (w.below F)).subgroupOf U))
    (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ) (Ffn : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hφ : ∀ g, ∀ k ∈ localRamBaseSubgroup (w.below F), φ (g * k) = φ g)
    (hF : ∀ g, ∀ u ∈ U, Ffn (g * u) = Ffn g)
    {S : Set (GL (Fin 2) (New.LocField (w.below F)))} (hS : IsCompact S)
    (hsupp : ∀ g, φ g ≠ 0 → g ∈ S) :
    letI := Fintype.ofFinite (U ⧸ (localRamBaseSubgroup (w.below F)).subgroupOf U)
    ∑' r : GL (Fin 2) (New.LocField (w.below F)) ⧸ localRamBaseSubgroup (w.below F),
        φ r.out * Ffn r.out =
      ∑' q : GL (Fin 2) (New.LocField (w.below F)) ⧸ U,
        (∑ u : U ⧸ (localRamBaseSubgroup (w.below F)).subgroupOf U, φ (q.out * u.out.1)) * Ffn q.out := by
  let _ := Fintype.ofFinite (U ⧸ (localRamBaseSubgroup (w.below F)).subgroupOf U)
  let v := w.below F; let K_ram := localRamBaseSubgroup v
  let e := QBCR.quotientTowerEquiv K_ram U hKU
  let G := GL (Fin 2) (New.LocField v)
  let term : (G ⧸ U) × (U ⧸ K_ram.subgroupOf U) → ℂ :=
    fun p ↦ φ (p.1.out * p.2.out.1) * Ffn p.1.out
  have hterm (p : (G ⧸ U) × (U ⧸ K_ram.subgroupOf U)) :
      φ (e p).out * Ffn (e p).out = term p := by
    rcases p with ⟨q, u⟩
    have heq : e (q, u) = QuotientGroup.mk (q.out * u.out.1) := by
      conv_lhs => rw [← Quotient.out_eq' u]
      rfl
    have hk : (q.out * u.out.1)⁻¹ * (e (q, u)).out ∈ K_ram :=
      QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e (q, u))).symm)
    have h1 : (e (q, u)).out = q.out * u.out.1 * ((q.out * u.out.1)⁻¹ * (e (q, u)).out) := by group
    dsimp only [term]
    rw [h1, hφ _ _ hk, hF _ _ (hKU hk), hF _ _ u.out.2]
  have hfin_q : {q : G ⧸ U | ∃ u : U ⧸ K_ram.subgroupOf U, term (q, u) ≠ 0}.Finite :=
    (QBCR.finite_coset_of_isCompact_isOpen U hU_open hS).subset fun q ⟨u, hu⟩ ↦
      ⟨u.out.1, u.out.2, hsupp _ (left_ne_zero_of_mul hu)⟩
  have hfin_p : (Function.support term).Finite :=
    (hfin_q.prod Set.finite_univ).subset fun ⟨q, u⟩ hp ↦ ⟨⟨u, hp⟩, Set.mem_univ _⟩
  have hsum : Summable term := summable_of_ne_finset_zero (s := hfin_p.toFinset) fun x hx ↦
    Classical.byContradiction fun hne ↦ hx (hfin_p.mem_toFinset.mpr hne)
  calc ∑' r : G ⧸ K_ram, φ r.out * Ffn r.out
      = ∑' p : (G ⧸ U) × (U ⧸ K_ram.subgroupOf U), φ (e p).out * Ffn (e p).out :=
        (Equiv.tsum_eq e fun r ↦ φ r.out * Ffn r.out).symm
    _ = ∑' p : (G ⧸ U) × (U ⧸ K_ram.subgroupOf U), term p := tsum_congr hterm
    _ = ∑' q : G ⧸ U, ∑' u : U ⧸ K_ram.subgroupOf U, term (q, u) :=
        hsum.tsum_prod' fun _ ↦ Summable.of_finite
    _ = ∑' q : G ⧸ U, (∑ u : U ⧸ K_ram.subgroupOf U, φ (q.out * u.out.1)) * Ffn q.out :=
        tsum_congr fun q ↦ by rw [tsum_fintype, Finset.sum_mul]

theorem gl2ConvOp_ramUnit_eq_self_of_K1 [NumberField.IsTotallyReal F] {d : ℕ}
    (hd : 0 < d) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ 0) f = f := by
  let v := w.below F; let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v; let K_ram := localRamBaseSubgroup v
  have hv_ram : v ∈ quadRamSet F d := ⟨w, rfl, hram⟩
  have hndvd : ¬ v.asIdeal ∣ 𝔫.1 := not_dvd_of_mem_quadRamSet F h2 hsplit_n hv_ram
  have hloc_ram : localQuadRamSubgroup F d 𝔫 v = K_ram := by
    simp [localQuadRamSubgroup, hv_ram, K_ram]
  have hloc_K1 : localK1 𝔫 v = K_v := localK1_eq_localIntGL_of_not_dvd 𝔫 hndvd
  have hf_K1 := mem_invariantSubmodule_iff.mp hf
  have hf_ram : ∀ u ∈ quadRamBaseSubgroup F d 𝔫, ∀ z g, f z (g * u) = f z g :=
    fun u hu ↦ hf_K1 u hu.1
  have hKram_le_I : K_ram ≤ I_v := QBCR.localRamBaseSubgroup_le_localIwahori v
  have hKram_le_K : K_ram ≤ K_v := hKram_le_I.trans (QBCR.localIwahori_le_localIntGL v)
  have hfin_K : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_I : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  obtain ⟨hsum_K_det, hsum_I_χ, _⟩ := QBCR.vanishing_coset_sums hd hd8 hσ w hwσ hram
  ext z g
  have hsmul : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ 0) f z g =
      ramNormCoeff v *
        gl2ConvOp (quadRamBaseSubgroup F d 𝔫)
          (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v}
            (singlePlaceFn v (localRamUnitFn F d w hwσ))) f z g := by
    simp only [ramHeckePowTestFn, gl2ConvOp, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]; rfl
  rw [hsmul, gl2ConvOp_pureTensorGL2_single (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) v
    (by rw [singlePlaceFn_self, hloc_ram]; exact isLocalTestFn_localRamUnitFn hd hd8 hσ w hwσ hram)
    hf_ram, singlePlaceFn_self]
  let Ffn (x : GL (Fin 2) (New.LocField v)) : ℂ := f z (g * singlePlaceGL v x)
  have hF_K (x u) (hu : u ∈ K_v) : Ffn (x * u) = Ffn x := by
    dsimp only [Ffn]; rw [map_mul, ← mul_assoc]
    exact hf_K1 (singlePlaceGL v u) (show u ∈ localK1 𝔫 v from hloc_K1.symm ▸ hu) z (g * singlePlaceGL v x)
  have hF_I (x u) (hu : u ∈ I_v) : Ffn (x * u) = Ffn x :=
    hF_K x u (QBCR.localIwahori_le_localIntGL v hu)
  let e_loc : (GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v) ≃
      (GL (Fin 2) (New.LocField v) ⧸ K_ram) :=
    { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
        QuotientGroup.eq.mpr (hloc_ram ▸ QuotientGroup.leftRel_apply.mp h)
      invFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
        QuotientGroup.eq.mpr (hloc_ram.symm ▸ QuotientGroup.leftRel_apply.mp h)
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }
  have htsum_eq : ∑' r : GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v,
        localRamUnitFn F d w hwσ r.out * Ffn r.out =
      ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, localRamUnitFn F d w hwσ r.out * Ffn r.out := by
    rw [← e_loc.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K_ram r.out
    have hmk : e_loc r = QuotientGroup.mk (s := K_ram) r.out := by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      rfl
    rw [show (e_loc r).out = r.out * k.1 from by simpa [hmk] using hk,
      (isLocalTestFn_localRamUnitFn hd hd8 hσ w hwσ hram).2.1 k.1 k.2, hF_K _ _ (hKram_le_K k.2)]
  change ramNormCoeff v * (∑' r : GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v,
      localRamUnitFn F d w hwσ r.out * Ffn r.out) = f z g
  rw [htsum_eq]
  let E₁ : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ if x ∈ K_v then 1 else 0
  let E_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ if x ∈ K_v then localQuadChar F d w hwσ x.det else 0
  let E_I : GL (Fin 2) (New.LocField v) → ℂ :=
    fun x ↦ if x ∈ I_v then ((v.q : ℂ) + 1) * localQuadCharVal F d w hwσ (x.1 0 0) else 0
  have hsum_of (φ : GL (Fin 2) (New.LocField v) → ℂ) (hφ : ∀ x, φ x ≠ 0 → x ∈ (K_v : Set _)) :
      Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦ φ r.out * Ffn r.out) := by
    have hf' := finite_coset_ramBase (φ := fun x ↦ φ x * Ffn x) hd8 w hram
      (New.isCompact_localIntGL v) fun x hx ↦ hφ x (left_ne_zero_of_mul hx)
    exact summable_of_ne_finset_zero (s := hf'.toFinset) fun r hr ↦
      Classical.byContradiction fun hne ↦ hr (hf'.mem_toFinset.mpr hne)
  have hE1_s (x) (hx : E₁ x ≠ 0) : x ∈ (K_v : Set _) :=
    Classical.byContradiction fun h ↦ hx (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  have hEη_s (x) (hx : E_η x ≠ 0) : x ∈ (K_v : Set _) :=
    Classical.byContradiction fun h ↦ hx (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  have hEI_s (x) (hx : E_I x ≠ 0) : x ∈ (I_v : Set _) :=
    Classical.byContradiction fun h ↦ hx (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  have hsplit : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, localRamUnitFn F d w hwσ r.out * Ffn r.out =
      (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, E₁ r.out * Ffn r.out) +
      (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, E_η r.out * Ffn r.out) +
      (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, E_I r.out * Ffn r.out) := by
    have heq (r : GL (Fin 2) (New.LocField v) ⧸ K_ram) :
        localRamUnitFn F d w hwσ r.out * Ffn r.out =
          E₁ r.out * Ffn r.out + E_η r.out * Ffn r.out + E_I r.out * Ffn r.out := by
      dsimp only [localRamUnitFn, E₁, E_η, E_I]; split_ifs <;> ring
    simp_rw [heq]
    have s1 := hsum_of E₁ hE1_s; have s2 := hsum_of E_η hEη_s
    have s3 := hsum_of E_I fun x hx ↦ QBCR.localIwahori_le_localIntGL v (hEI_s x hx)
    rw [Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2]
  have h1 : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, E₁ r.out * Ffn r.out =
      (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) * f z g := by
    rw [ram_fiber_tsum F w hKram_le_K (New.isOpen_localIntGL v) hfin_K E₁ Ffn
      (fun x k hk ↦ by simp only [E₁, K_v.mul_mem_cancel_right (hKram_le_K hk)])
      hF_K (New.isCompact_localIntGL v) hE1_s]
    rw [tsum_eq_single (QuotientGroup.mk 1) fun q hq ↦ by
      have hnot : q.out ∉ K_v := fun h ↦ hq (by
        rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr (by simpa using K_v.inv_mem h))
      simp [E₁, fun u : K_v ⧸ K_ram.subgroupOf K_v ↦ show q.out * u.out.1 ∉ K_v by
        rwa [K_v.mul_mem_cancel_right u.out.2]]]
    obtain ⟨k₁, hk₁⟩ := QuotientGroup.mk_out_eq_mul K_v (1 : GL (Fin 2) (New.LocField v))
    have h1K : (QuotientGroup.mk (s := K_v) (1 : GL (Fin 2) (New.LocField v))).out ∈ K_v := by
      rw [hk₁, one_mul]; exact k₁.2
    have hsum1 : ∑ u : K_v ⧸ K_ram.subgroupOf K_v,
        E₁ ((QuotientGroup.mk (s := K_v) 1).out * u.out.1) =
        (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) := by
      simp only [E₁, fun u : K_v ⧸ K_ram.subgroupOf K_v ↦ K_v.mul_mem h1K u.out.2, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card]
    rw [hsum1, show Ffn (QuotientGroup.mk (s := K_v) 1).out = f z g from by
      simpa [Ffn] using hF_K 1 _ h1K]
  have h2_zero : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, E_η r.out * Ffn r.out = 0 := by
    rw [ram_fiber_tsum F w hKram_le_K (New.isOpen_localIntGL v) hfin_K E_η Ffn
      (fun x k hk ↦ by
        simp only [E_η, K_v.mul_mem_cancel_right (hKram_le_K hk), map_mul,
          QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram,
          (QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).2.2, mul_one])
      hF_K (New.isCompact_localIntGL v) hEη_s]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hinner : ∑ u : K_v ⧸ K_ram.subgroupOf K_v, E_η (q.out * u.out.1) = 0 := by
      by_cases hq : q.out ∈ K_v
      · have ht (u : K_v ⧸ K_ram.subgroupOf K_v) : E_η (q.out * u.out.1) =
            localQuadChar F d w hwσ q.out.det * localQuadChar F d w hwσ u.out.1.det := by
          simp only [E_η, K_v.mul_mem hq u.out.2, ↓reduceIte, map_mul,
            QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram]
        simp_rw [ht, ← Finset.mul_sum]; rw [hsum_K_det, mul_zero]
      · exact Finset.sum_eq_zero fun u _ ↦ by simp [E_η, K_v.mul_mem_cancel_right u.out.2, hq]
    rw [hinner, zero_mul]
  have h3_zero : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, E_I r.out * Ffn r.out = 0 := by
    rw [ram_fiber_tsum F w hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I E_I Ffn
      (fun x k hk ↦ by
        by_cases hx : x ∈ I_v
        · simp only [E_I, hx, I_v.mul_mem hx (hKram_le_I hk), ↓reduceIte,
            QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hx (hKram_le_I hk),
            (QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1, mul_one]
        · have hxk : x * k ∉ I_v := fun h ↦ hx (by simpa using I_v.mul_mem h (I_v.inv_mem (hKram_le_I hk)))
          simp only [E_I, hx, hxk, ↓reduceIte])
      hF_I (QBCR.isCompact_localIwahori v) hEI_s]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hinner : ∑ u : I_v ⧸ K_ram.subgroupOf I_v, E_I (q.out * u.out.1) = 0 := by
      by_cases hq : q.out ∈ I_v
      · have ht (u : I_v ⧸ K_ram.subgroupOf I_v) : E_I (q.out * u.out.1) =
            (((v.q : ℂ) + 1) * localQuadCharVal F d w hwσ (q.out.1 0 0)) *
              localQuadCharVal F d w hwσ (u.out.1.1 0 0) := by
          simp only [E_I, I_v.mul_mem hq u.out.2, ↓reduceIte,
            QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hq u.out.2]; ring
        simp_rw [ht, ← Finset.mul_sum]; rw [hsum_I_χ, mul_zero]
      · exact Finset.sum_eq_zero fun u _ ↦ by simp [E_I, I_v.mul_mem_cancel_right u.out.2, hq]
    rw [hinner, zero_mul]
  rw [hsplit, h1, h2_zero, h3_zero, add_zero, add_zero, ← mul_assoc, ramNormCoeff,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by
      rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)), one_mul]

end RamGlobal

end Lib.HilbertGalois
