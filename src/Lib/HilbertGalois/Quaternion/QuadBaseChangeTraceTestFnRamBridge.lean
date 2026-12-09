module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRam
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnConjAvg
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnLocLevel
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Lib.Speed
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Local ramified conjugation-average orbital bridge

For a tamely ramified place `v ∈ quadRamSet F d` (`d ≡ 1 mod 8`), proves:
* `localQuadRamConjAvg_conj_inv`: `localK1 (quadRamModulus F d 𝔫) v`-conjugation invariance.
* `local_orbital_ramConjAvg_eq` and `local_orbital_ramConjAvg_ramHeckeTPow_shift`:
  `[K_ram,v : K''_v]⁻¹ * O_{K₁(𝔪)_v}(localQuadRamConjAvg v (ramNormCoeff v • φ), δ) = O_{K_v}(localKAvg v K_ram φ, δ)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

section RamBridge

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma localQuadRamConjAvg_conj_inv {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d)
    {φ : GL (Fin 2) (New.LocField v) → ℂ}
    (hφ : IsLocalTestFn (localRamBaseSubgroup v) φ)
    {u : GL (Fin 2) (New.LocField v)} (hu : u ∈ localK1 (quadRamModulus F d 𝔫) v)
    (x : GL (Fin 2) (New.LocField v)) :
    localQuadRamConjAvg F d 𝔫 v φ (u⁻¹ * x * u) = localQuadRamConjAvg F d 𝔫 v φ x := by
  have hfin := finite_localQuadRamQuot F h2 hsplit_n hv
  let _ := Fintype.ofFinite (LocalQuadRamQuot F d 𝔫 v)
  have hloc : localQuadRamSubgroup F d 𝔫 v = localRamBaseSubgroup v := by
    simp [localQuadRamSubgroup, hv]
  simp only [localQuadRamConjAvg, finsum_eq_sum_of_fintype]
  let u₀ : localK1 (quadRamModulus F d 𝔫) v := ⟨u, hu⟩
  let e : LocalQuadRamQuot F d 𝔫 v ≃ LocalQuadRamQuot F d 𝔫 v :=
    { toFun := Quotient.lift (fun a ↦ QuotientGroup.mk (a * u₀⁻¹)) fun a b h ↦ QuotientGroup.eq.mpr (by
        have hcore : a.1⁻¹ * b.1 ∈ localQuadRamCore F d 𝔫 v :=
          (QuotientGroup.leftRel_apply (s := (localQuadRamCore F d 𝔫 v).subgroupOf _)).mp h
        change (a.1 * u⁻¹)⁻¹ * (b.1 * u⁻¹) ∈ localQuadRamCore F d 𝔫 v
        rw [show (a.1 * u⁻¹)⁻¹ * (b.1 * u⁻¹) = u * (a.1⁻¹ * b.1) * u⁻¹ by group]
        exact localQuadRamCore_conj_mem F h2 hsplit_n v hu hcore)
      invFun := Quotient.lift (fun a ↦ QuotientGroup.mk (a * u₀)) fun a b h ↦ QuotientGroup.eq.mpr (by
        have hcore : a.1⁻¹ * b.1 ∈ localQuadRamCore F d 𝔫 v :=
          (QuotientGroup.leftRel_apply (s := (localQuadRamCore F d 𝔫 v).subgroupOf _)).mp h
        change (a.1 * u)⁻¹ * (b.1 * u) ∈ localQuadRamCore F d 𝔫 v
        rw [show (a.1 * u)⁻¹ * (b.1 * u) = u⁻¹ * (a.1⁻¹ * b.1) * (u⁻¹)⁻¹ by group]
        exact localQuadRamCore_conj_mem F h2 hsplit_n v ((localK1 _ v).inv_mem hu) hcore)
      left_inv := Quotient.ind fun a ↦ by change QuotientGroup.mk (a * u₀⁻¹ * u₀) = _; simp
      right_inv := Quotient.ind fun a ↦ by change QuotientGroup.mk (a * u₀ * u₀⁻¹) = _; simp }
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  have hmk : e q = QuotientGroup.mk (q.out * u₀⁻¹) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul
    ((localQuadRamCore F d 𝔫 v).subgroupOf (localK1 (quadRamModulus F d 𝔫) v)) (q.out * u₀⁻¹)
  have hout : (e q).out.1 = q.out.1 * u⁻¹ * k.1.1 := by
    have := congrArg (fun a : localK1 (quadRamModulus F d 𝔫) v ↦ a.1) hk
    simpa [hmk, u₀] using this
  have hk_ram : k.1.1 ∈ localRamBaseSubgroup v := hloc ▸ k.2.2
  rw [hout, show q.out.1 * u⁻¹ * k.1.1 * x * (q.out.1 * u⁻¹ * k.1.1)⁻¹ =
      (q.out.1 * u⁻¹ * k.1.1 * (q.out.1 * u⁻¹)⁻¹) * (q.out.1 * (u⁻¹ * x * u) * q.out.1⁻¹) *
      (q.out.1 * u⁻¹ * k.1.1⁻¹ * (q.out.1 * u⁻¹)⁻¹) by group]
  have h1 : q.out.1 * u⁻¹ * k.1.1 * (q.out.1 * u⁻¹)⁻¹ ∈ localRamBaseSubgroup v :=
    hloc ▸ (localQuadRamCore_conj_mem F h2 hsplit_n v ((localK1 _ v).mul_mem q.out.2 ((localK1 _ v).inv_mem hu)) k.2).2
  have h2' : q.out.1 * u⁻¹ * k.1.1⁻¹ * (q.out.1 * u⁻¹)⁻¹ ∈ localRamBaseSubgroup v :=
    hloc ▸ (localQuadRamCore_conj_mem F h2 hsplit_n v ((localK1 _ v).mul_mem q.out.2 ((localK1 _ v).inv_mem hu))
      ((localQuadRamCore F d 𝔫 v).inv_mem k.2)).2
  rw [hφ.2.1 _ h2', hφ.1 _ h1]

theorem local_orbital_ramConjAvg_eq {d : ℕ} (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    {φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ}
    (hφ : IsLocalTestFn (localRamBaseSubgroup (w.below F)) φ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let K₁ := localK1 (quadRamModulus F d 𝔫) v
    let K_ram := localRamBaseSubgroup v
    let K'' := localQuadRamCore F d 𝔫 v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    ((Nat.card (K_ram ⧸ K''.subgroupOf K_ram) : ℂ)⁻¹) *
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (K₁ : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K₁.map (MulAut.conj p.out).toMonoidHom) *
          localQuadRamConjAvg F d 𝔫 v φ (p.out⁻¹ * δ * p.out)) =
    (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) *
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          localKAvg v K_ram φ (q.out⁻¹ * δ * q.out)) := by
  intro v K_v K₁ K_ram K'' Z_δ
  have hv_ram : v ∈ quadRamSet F d := ⟨w, rfl, hram⟩
  have hloc : localQuadRamSubgroup F d 𝔫 v = K_ram := by simp [localQuadRamSubgroup, hv_ram, K_ram]
  have hK1_le : K₁ ≤ K_v := fun g hg ↦ ((mem_localK1_iff _ v g).mp hg).1
  have hKram_le : K_ram ≤ K_v :=
    (QBCR.localRamBaseSubgroup_le_localIwahori v).trans (QBCR.localIwahori_le_localIntGL v)
  have hK''_le_K1 : K'' ≤ K₁ := inf_le_left
  have hK''_le_Kram : K'' ≤ K_ram := by
    intro g hg; have := hg.2; rwa [hloc] at this
  have hKram_open : IsOpen (K_ram : Set (GL (Fin 2) (New.LocField v))) := by
    have hle : localPrincipalCong v 1 ≤ K_ram := fun g hg ↦ by
      obtain ⟨h1, h2, hcong⟩ := mem_localPrincipalCong_iff.mp hg
      let M : GL (Fin 2) (New.LocInt v) :=
        { val := Matrix.of fun i j ↦ ⟨g.1 i j, h1 i j⟩
          inv := Matrix.of fun i j ↦ ⟨g⁻¹.1 i j, h2 i j⟩
          val_inv := Matrix.ext fun i j ↦ Subtype.ext <| by
            have hm := congrArg (fun N : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦ N i j) g.mul_inv
            simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply] at hm ⊢
            by_cases hij : i = j <;> simpa [hij] using hm
          inv_val := Matrix.ext fun i j ↦ Subtype.ext <| by
            have hm := congrArg (fun N : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦ N i j) g.inv_mul
            simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply] at hm ⊢
            by_cases hij : i = j <;> simpa [hij] using hm }
      refine ⟨M, ?_, Units.ext <| Matrix.ext fun i j ↦ rfl⟩
      have hres : Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v)) M = 1 := by
        refine Units.ext <| Matrix.ext fun i j ↦ ?_
        have hlt : Valued.v (g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) < 1 :=
          (hcong i j).trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
        let z : New.LocInt v := ⟨g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j,
          (New.mem_LocInt).mpr (le_of_lt hlt)⟩
        have hz0 : IsLocalRing.residue (New.LocInt v) z = 0 := by
          refine (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
            (mem_nonunits_iff.mpr fun hu ↦ ?_))
          obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
          have hmul : (z : New.LocField v) * (y : New.LocField v) = 1 := congrArg Subtype.val hy
          have hyle : Valued.v (y : New.LocField v) ≤ 1 := by
            have := y.2; rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at this
          have hv1 := congrArg Valued.v hmul
          rw [map_mul, map_one] at hv1
          exact absurd hv1 (ne_of_lt ((mul_le_mul_of_nonneg_left hyle zero_le).trans_lt
            (by simpa [z] using hlt)))
        have hz_eq : z = M.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocInt v)) i j :=
          Subtype.ext (by by_cases hij : i = j <;> simp [z, M, hij, Matrix.one_apply])
        rw [hz_eq, map_sub, sub_eq_zero] at hz0
        change IsLocalRing.residue (New.LocInt v) (M.1 i j) =
          (1 : Matrix (Fin 2) (Fin 2) (New.ResField v)) i j
        rw [hz0]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      change Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v)) M ∈
        resRamSubgroup (New.ResField v)
      rw [hres]; exact one_mem _
    exact Subgroup.isOpen_mono hle (isOpen_localPrincipalCong v 1)
  have hfin_K_K1 : Finite (K_v ⧸ K₁.subgroupOf K_v) :=
    finite_quot_of_compact_open (New.isCompact_localIntGL v) (isOpen_localK1 _ v)
  have hfin_K_ram : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_K1_K'' : Finite (K₁ ⧸ K''.subgroupOf K₁) := finite_localQuadRamQuot F h2 hsplit_n hv_ram
  have hfin_Kram_K'' : Finite (K_ram ⧸ K''.subgroupOf K_ram) :=
    finite_quot_of_compact_open
      ((New.isCompact_localIntGL v).of_isClosed_subset
        (Subgroup.isClosed_of_isOpen _ hKram_open) hKram_le)
      ((isOpen_localK1 _ v).inter (hloc ▸ hKram_open))
  let _ := Fintype.ofFinite (K_v ⧸ K₁.subgroupOf K_v)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (K₁ ⧸ K''.subgroupOf K₁)
  let _ := Fintype.ofFinite (K_ram ⧸ K''.subgroupOf K_ram)
  have hS_ex : ∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ x, localQuadRamConjAvg F d 𝔫 v φ x ≠ 0 → x ∈ S := by
    have hKram_c : IsCompact (K_ram : Set (GL (Fin 2) (New.LocField v))) :=
      (New.isCompact_localIntGL v).of_isClosed_subset
        (Subgroup.isClosed_of_isOpen _ hKram_open) hKram_le
    let S₀ : Set (GL (Fin 2) (New.LocField v)) :=
      ⋃ q ∈ hφ.2.2.toFinset, (fun k ↦ q.out * k) '' (K_ram : Set _)
    have hS0_c : IsCompact S₀ := hφ.2.2.toFinset.finite_toSet.isCompact_biUnion fun q _ ↦
      hKram_c.image (continuous_const.mul continuous_id)
    have hS0_s (x : GL (Fin 2) (New.LocField v)) (hx : φ x ≠ 0) : x ∈ S₀ := by
      let q : GL (Fin 2) (New.LocField v) ⧸ K_ram := QuotientGroup.mk x
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K_ram x
      have hq : q ∈ hφ.2.2.toFinset := hφ.2.2.mem_toFinset.mpr (by
        change φ q.out ≠ 0; rwa [show q.out = x * k.1 from hk, hφ.2.1 k.1 k.2])
      exact Set.mem_biUnion hq ⟨k.1⁻¹, K_ram.inv_mem k.2, by
        rw [show q.out = x * k.1 from hk]; group⟩
    let S : Set (GL (Fin 2) (New.LocField v)) :=
      ⋃ u : LocalQuadRamQuot F d 𝔫 v, (fun y ↦ u.out.1⁻¹ * y * u.out.1) '' S₀
    refine ⟨S, isCompact_iUnion fun u ↦ hS0_c.image (by fun_prop), fun x hx ↦ ?_⟩
    rw [localQuadRamConjAvg, finsum_eq_sum_of_fintype] at hx
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact Set.mem_iUnion.mpr ⟨u, u.out.1 * x * u.out.1⁻¹, hS0_s _ hu, by group⟩
  obtain ⟨S, hSc, hSs⟩ := hS_ex
  rw [local_orbital_sub_eq_avg v (QBCR.v_two_eq_one_of_ram hd8 w hram) hK1_le hfin_K_K1 δ hreg
    (fun u hu x ↦ localQuadRamConjAvg_conj_inv F h2 hsplit_n hv_ram hφ hu x) hSc hSs,
    ← tsum_mul_left, ← tsum_mul_left]
  have hinner (x : GL (Fin 2) (New.LocField v)) :
      ∑ k : K_v ⧸ K₁.subgroupOf K_v, localQuadRamConjAvg F d 𝔫 v φ (k.out.1⁻¹ * x * k.out.1) =
        (Nat.card (K_ram ⧸ K''.subgroupOf K_ram) : ℂ) *
        (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) * localKAvg v K_ram φ x := by
    let f₁ : K₁.subgroupOf K_v →* K₁ := { toFun := fun a ↦ ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hf₁ : Function.Surjective f₁ := fun b ↦ ⟨⟨⟨b.1, hK1_le b.2⟩, b.2⟩, rfl⟩
    let e₁ : (K_v ⧸ K₁.subgroupOf K_v) × (K₁ ⧸ K''.subgroupOf K₁) ≃ K_v ⧸ K''.subgroupOf K_v :=
      (Equiv.prodCongr (Equiv.refl _) (QBCR.quotientComapEquiv f₁ hf₁ (K''.subgroupOf K₁)).symm).trans
        (QBCR.quotientTowerEquiv (K''.subgroupOf K_v) (K₁.subgroupOf K_v) fun _ h ↦ hK''_le_K1 h)
    let f₂ : K_ram.subgroupOf K_v →* K_ram := { toFun := fun a ↦ ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hf₂ : Function.Surjective f₂ := fun b ↦ ⟨⟨⟨b.1, hKram_le b.2⟩, b.2⟩, rfl⟩
    let e₂ : (K_v ⧸ K_ram.subgroupOf K_v) × (K_ram ⧸ K''.subgroupOf K_ram) ≃ K_v ⧸ K''.subgroupOf K_v :=
      (Equiv.prodCongr (Equiv.refl _) (QBCR.quotientComapEquiv f₂ hf₂ (K''.subgroupOf K_ram)).symm).trans
        (QBCR.quotientTowerEquiv (K''.subgroupOf K_v) (K_ram.subgroupOf K_v) fun _ h ↦ hK''_le_Kram h)
    have hfin_K_K'' : Finite (K_v ⧸ K''.subgroupOf K_v) := Finite.of_equiv _ e₁
    let _ := Fintype.ofFinite (K_v ⧸ K''.subgroupOf K_v)
    have h_bi_K'' (a b : K_v) (hab : a.1⁻¹ * b.1 ∈ K'') : φ (a.1⁻¹ * x * a.1) = φ (b.1⁻¹ * x * b.1) := by
      have hram_ab : a.1⁻¹ * b.1 ∈ K_ram := hK''_le_Kram hab
      rw [show b.1⁻¹ * x * b.1 = (a.1⁻¹ * b.1)⁻¹ * (a.1⁻¹ * x * a.1) * (a.1⁻¹ * b.1) by group,
        hφ.2.1 _ hram_ab, hφ.1 _ (K_ram.inv_mem hram_ab)]
    have hL : ∑ k : K_v ⧸ K₁.subgroupOf K_v, localQuadRamConjAvg F d 𝔫 v φ (k.out.1⁻¹ * x * k.out.1) =
        ∑ m : K_v ⧸ K''.subgroupOf K_v, φ (m.out.1⁻¹ * x * m.out.1) := by
      simp_rw [localQuadRamConjAvg, finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e₁ _ _ fun ⟨k, u⟩ ↦ ?_
      have hsq : u.out.1 ^ 2 ∈ K'' := sq_mem_localQuadRamCore F h2 hsplit_n v u.out.2
      have h1 : u.out.1 * (k.out.1⁻¹ * x * k.out.1) * u.out.1⁻¹ =
          (k.out.1 * u.out.1⁻¹)⁻¹ * x * (k.out.1 * u.out.1⁻¹) := by group
      rw [h1]
      have hsame : (k.out.1 * u.out.1⁻¹)⁻¹ * (e₁ (k, u)).out.1 ∈ K'' := by
        have he1_mk : e₁ (k, u) = QuotientGroup.mk (k.out * ⟨u.out.1, hK1_le u.out.2⟩) := by
          have hsub_eq : (QBCR.quotientComapEquiv f₁ hf₁ (K''.subgroupOf K₁)).symm u =
              QuotientGroup.mk ⟨⟨u.out.1, hK1_le u.out.2⟩, u.out.2⟩ := by
            apply (QBCR.quotientComapEquiv f₁ hf₁ (K''.subgroupOf K₁)).injective
            rw [Equiv.apply_symm_apply]; exact (QuotientGroup.out_eq' u).symm
          change QBCR.quotientTowerEquiv (K''.subgroupOf K_v) (K₁.subgroupOf K_v)
              (fun _ h ↦ hK''_le_K1 h)
              (k, (QBCR.quotientComapEquiv f₁ hf₁ (K''.subgroupOf K₁)).symm u) = _
          rw [hsub_eq]; rfl
        have hout_rel : (k.out.1 * u.out.1)⁻¹ * (e₁ (k, u)).out.1 ∈ K'' :=
          (QuotientGroup.eq.mp (he1_mk.symm.trans (QuotientGroup.out_eq' (e₁ (k, u))).symm) :
            (k.out * ⟨u.out.1, hK1_le u.out.2⟩)⁻¹ * (e₁ (k, u)).out ∈ K''.subgroupOf K_v)
        rw [show (k.out.1 * u.out.1⁻¹)⁻¹ * (e₁ (k, u)).out.1 =
            (u.out.1 ^ 2) * ((k.out.1 * u.out.1)⁻¹ * (e₁ (k, u)).out.1) by rw [sq]; group]
        exact K''.mul_mem hsq hout_rel
      exact h_bi_K'' ⟨k.out.1 * u.out.1⁻¹, K_v.mul_mem k.out.2 (K_v.inv_mem (hK1_le u.out.2))⟩
        (e₁ (k, u)).out hsame
    have hR : ∑ m : K_v ⧸ K''.subgroupOf K_v, φ (m.out.1⁻¹ * x * m.out.1) =
        (Nat.card (K_ram ⧸ K''.subgroupOf K_ram) : ℂ) *
          ∑ r : K_v ⧸ K_ram.subgroupOf K_v, φ (r.out.1⁻¹ * x * r.out.1) := by
      rw [← Fintype.sum_equiv e₂ (fun p ↦ φ (p.1.out.1⁻¹ * x * p.1.out.1)) _ fun ⟨r, h⟩ ↦ ?_,
        Fintype.sum_prod_type]
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
          ← Finset.mul_sum]
      · have he2_mk : e₂ (r, h) = QuotientGroup.mk (r.out * ⟨h.out.1, hKram_le h.out.2⟩) := by
          have hsub_eq : (QBCR.quotientComapEquiv f₂ hf₂ (K''.subgroupOf K_ram)).symm h =
              QuotientGroup.mk ⟨⟨h.out.1, hKram_le h.out.2⟩, h.out.2⟩ := by
            apply (QBCR.quotientComapEquiv f₂ hf₂ (K''.subgroupOf K_ram)).injective
            rw [Equiv.apply_symm_apply]; exact (QuotientGroup.out_eq' h).symm
          change QBCR.quotientTowerEquiv (K''.subgroupOf K_v) (K_ram.subgroupOf K_v)
              (fun _ h ↦ hK''_le_Kram h)
              (r, (QBCR.quotientComapEquiv f₂ hf₂ (K''.subgroupOf K_ram)).symm h) = _
          rw [hsub_eq]; rfl
        have hout_rel : (r.out.1 * h.out.1)⁻¹ * (e₂ (r, h)).out.1 ∈ K'' :=
          (QuotientGroup.eq.mp (he2_mk.symm.trans (QuotientGroup.out_eq' (e₂ (r, h))).symm) :
            (r.out * ⟨h.out.1, hKram_le h.out.2⟩)⁻¹ * (e₂ (r, h)).out ∈ K''.subgroupOf K_v)
        have hram_rel : r.out.1⁻¹ * (e₂ (r, h)).out.1 ∈ K_ram := by
          rw [show r.out.1⁻¹ * (e₂ (r, h)).out.1 = h.out.1 * ((r.out.1 * h.out.1)⁻¹ * (e₂ (r, h)).out.1) by group]
          exact K_ram.mul_mem h.out.2 (hK''_le_Kram hout_rel)
        rw [show (e₂ (r, h)).out.1⁻¹ * x * (e₂ (r, h)).out.1 =
            (r.out.1⁻¹ * (e₂ (r, h)).out.1)⁻¹ * (r.out.1⁻¹ * x * r.out.1) * (r.out.1⁻¹ * (e₂ (r, h)).out.1) by group,
          hφ.2.1 _ hram_rel, hφ.1 _ (K_ram.inv_mem hram_rel)]
    rw [hL, hR, localKAvg, tsum_fintype]
    have hne : (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
    dsimp only [K_v] at hne ⊢
    field_simp [hne]
  refine tsum_congr fun q ↦ ?_
  have h1 : ∑ k : K_v ⧸ K₁.subgroupOf K_v,
        localQuadRamConjAvg F d 𝔫 v φ ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) =
      ∑ k : K_v ⧸ K₁.subgroupOf K_v,
        localQuadRamConjAvg F d 𝔫 v φ (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; group
  rw [h1, hinner]
  have hne : (Nat.card (K_ram ⧸ K''.subgroupOf K_ram) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hfin_Kram_K''⟩)
  dsimp only [Z_δ, K_v]
  field_simp [hne]

/-- Exact cancellation of `ramNormCoeff v = [K_v : K_ram]⁻¹` in the shifted ramified orbital bridge. -/
theorem local_orbital_ramConjAvg_ramHeckeTPow_shift {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (n : ℕ) (c_v : (New.LocField (w.below F))ˣ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let K₁ := localK1 (quadRamModulus F d 𝔫) v
    let K_ram := localRamBaseSubgroup v
    let K'' := localQuadRamCore F d 𝔫 v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) c_v
    ((Nat.card (K_ram ⧸ K''.subgroupOf K_ram) : ℂ)⁻¹) *
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (K₁ : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K₁.map (MulAut.conj p.out).toMonoidHom) *
          localQuadRamConjAvg F d 𝔫 v
            (fun x ↦ (ramNormCoeff v • localRamHeckeTPow F d w hwσ n) (s_v * x))
            (p.out⁻¹ * δ * p.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localKAvg v K_ram (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x)) (q.out⁻¹ * δ * q.out) := by
  intro v K_v K₁ K_ram K'' Z_δ s_v
  have hcent (x : GL (Fin 2) (New.LocField v)) : s_v * x = x * s_v := Units.ext <| Matrix.ext fun i j ↦ by
    simp [s_v, Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hbase := isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram n
  have hshift : IsLocalTestFn K_ram (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x)) := by
    refine ⟨fun u hu g ↦ by dsimp only; rw [← mul_assoc, hcent u, mul_assoc, hbase.1 u hu],
      fun u hu g ↦ by dsimp only; rw [← mul_assoc, hbase.2.1 u hu], ?_⟩
    let e : (GL (Fin 2) (New.LocField v) ⧸ K_ram) ≃ (GL (Fin 2) (New.LocField v) ⧸ K_ram) :=
      { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (s_v * x)) fun a b h ↦ QuotientGroup.eq.mpr (by
          simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
        invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (s_v⁻¹ * x)) fun a b h ↦ QuotientGroup.eq.mpr (by
          simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
        left_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (s_v⁻¹ * (s_v * x)) = _; simp
        right_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (s_v * (s_v⁻¹ * x)) = _; simp }
    refine (hbase.2.2.preimage e.injective.injOn).subset fun q hq ↦ ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K_ram (s_v * q.out)
    have hmk : e q = QuotientGroup.mk (s_v * q.out) := by
      have h0 : ∀ x : GL (Fin 2) (New.LocField v),
          e (QuotientGroup.mk (s := K_ram) x) = QuotientGroup.mk (s := K_ram) (s_v * x) := fun _ ↦ rfl
      conv_lhs => rw [← QuotientGroup.out_eq' q, h0]
    change localRamHeckeTPow F d w hwσ n (e q).out ≠ 0
    rwa [show (e q).out = s_v * q.out * k.1 from by simpa [hmk] using hk, hbase.2.1 k.1 k.2]
  have hsmul_shift : (fun x ↦ (ramNormCoeff v • localRamHeckeTPow F d w hwσ n) (s_v * x)) =
      ramNormCoeff v • (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x)) := rfl
  have hloc :
      ((Nat.card (K_ram ⧸ K''.subgroupOf K_ram) : ℂ)⁻¹) *
        (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (K₁ : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K₁.map (MulAut.conj p.out).toMonoidHom) *
            localQuadRamConjAvg F d 𝔫 v
              (ramNormCoeff v • fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x))
              (p.out⁻¹ * δ * p.out)) =
      (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) *
        (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            localKAvg v K_ram
              (ramNormCoeff v • fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x))
              (q.out⁻¹ * δ * q.out)) :=
    local_orbital_ramConjAvg_eq F hd8 h2 𝔫 hsplit_n w hram δ hreg (isLocalTestFn_smul _ hshift)
  rw [hsmul_shift, hloc]
  have hKAvg_smul (x : GL (Fin 2) (New.LocField v)) :
      localKAvg v K_ram (ramNormCoeff v • fun y ↦ localRamHeckeTPow F d w hwσ n (s_v * y)) x =
        ramNormCoeff v * localKAvg v K_ram (fun y ↦ localRamHeckeTPow F d w hwσ n (s_v * y)) x := by
    simp only [localKAvg, Pi.smul_apply, smul_eq_mul, tsum_mul_left]; ring
  have htsum : (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localKAvg v K_ram (ramNormCoeff v • fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x))
          (q.out⁻¹ * δ * q.out)) =
      ramNormCoeff v * ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          localKAvg v K_ram (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x))
            (q.out⁻¹ * δ * q.out) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [hKAvg_smul]; ring
  rw [htsum, ← mul_assoc, ramNormCoeff]
  have hne : (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  change (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) *
      (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ)⁻¹ * _ = _
  rw [mul_inv_cancel₀ hne, one_mul]

end RamBridge

end Lib.HilbertGalois
