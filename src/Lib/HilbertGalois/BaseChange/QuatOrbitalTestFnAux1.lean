module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers

/-!
# Auxiliary double-coset factorization lemmas for `QuatOrbitalTestFn`

Extracts the generic finite-product factorization of `quatCentralTestFn` on a single double coset
and its helper lemmas for use by `QuatOrbitalTestFn`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
  Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section TestFnAux1

lemma testFnAux_mem_doubleCoset {G : Type*} [Group G] {K : Subgroup G} {g₀ y : G} :
    y ∈ (K : Set G) * {g₀} * (K : Set G) ↔ ∃ k₁ ∈ K, ∃ k₂ ∈ K, y = k₁ * g₀ * k₂ := by
  constructor
  · rintro ⟨_, ⟨k₁, hk₁, x₀, hx₀, rfl⟩, k₂, hk₂, rfl⟩
    rw [Set.mem_singleton_iff.mp hx₀]; exact ⟨k₁, hk₁, k₂, hk₂, rfl⟩
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩; exact ⟨k₁ * g₀, ⟨k₁, hk₁, g₀, rfl, rfl⟩, k₂, hk₂, rfl⟩

lemma testFnAux_proj_scalarAdelic {E : Type} [Field E] [NumberField E] (D : QuatAlg E)
    (φ : ∀ u : New.FinPlace E,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (u : New.FinPlace E) (z : (New.𝔸f E)ˣ) :
    Units.map (φ u).toMonoidHom (D.evalAt u (D.scalarAdelic z)) =
      scalar (Fin 2) (New.ideleAt u z) := by
  apply Units.ext
  have h1 : (D.evalAt u (D.scalarAdelic z)).val =
      algebraMap (New.LocField u) (D.atFinPlace u) (New.evalAt u z.val) :=
    QuaternionAlgebra.ext rfl rfl rfl rfl
  change φ u (D.evalAt u (D.scalarAdelic z)).val = (scalar (Fin 2) (New.ideleAt u z)).val
  rw [h1, (φ u).commutes]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, New.ideleAt]

lemma testFnAux_doubleCoset_right_cancel {G : Type*} [Group G] {K : Subgroup G} {g₀ x k : G}
    (hk : k ∈ K) :
    x * k ∈ (K : Set G) * {g₀} * (K : Set G) ↔ x ∈ (K : Set G) * {g₀} * (K : Set G) := by
  simp only [testFnAux_mem_doubleCoset]; constructor
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, ha, b * k⁻¹, K.mul_mem hb (K.inv_mem hk),
      by rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b * k, K.mul_mem hb hk, by group⟩

lemma testFnAux_doubleCoset_scalar_shift {R : Type*} [CommRing R]
    {K : Subgroup (GL (Fin 2) R)} {g₀ y : GL (Fin 2) R} {s : Rˣ}
    (hy : y ∈ (K : Set (GL (Fin 2) R)) * {g₀} * (K : Set (GL (Fin 2) R)))
    (hsy : scalar (Fin 2) s * y ∈ (K : Set (GL (Fin 2) R)) * {g₀} * (K : Set (GL (Fin 2) R))) :
    scalar (Fin 2) s * g₀ ∈ (K : Set (GL (Fin 2) R)) * {g₀} * (K : Set (GL (Fin 2) R)) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := testFnAux_mem_doubleCoset.mp hy
  rw [show scalar (Fin 2) s * (k₁ * g₀ * k₂) = k₁ * (scalar (Fin 2) s * g₀) * k₂ by
    rw [← mul_assoc, ← mul_assoc, scalar_commute s k₁]; group] at hsy
  obtain ⟨a, ha, b, hb, h⟩ := testFnAux_mem_doubleCoset.mp hsy
  refine testFnAux_mem_doubleCoset.mpr ⟨k₁⁻¹ * a, K.mul_mem (K.inv_mem hk₁) ha, b * k₂⁻¹,
    K.mul_mem hb (K.inv_mem hk₂), ?_⟩
  symm; calc k₁⁻¹ * a * g₀ * (b * k₂⁻¹) = k₁⁻¹ * (a * g₀ * b) * k₂⁻¹ := by group
    _ = k₁⁻¹ * (k₁ * (scalar (Fin 2) s * g₀) * k₂) * k₂⁻¹ := by rw [← h]
    _ = scalar (Fin 2) s * g₀ := by group

lemma testFnAux_finprod_chi_locIdele {E : Type} [Field E] [NumberField E]
    (χ : (New.𝔸f E)ˣ →* ℂˣ) (hχ_open : IsOpen (χ.ker : Set (New.𝔸f E)ˣ)) (z : (New.𝔸f E)ˣ) :
    ∏ᶠ u : New.FinPlace E, (χ (New.locIdele u (New.ideleAt u z)) : ℂ)⁻¹ = (χ z : ℂ)⁻¹ := by
  classical
  obtain ⟨T₀, hT₀⟩ := New.exists_finset_cover_mulSupport_ideleAt hχ_open (one_mem χ.ker)
  set T : Finset (New.FinPlace E) := T₀ ∪ (New.finite_setOf_valued_val_ne_one z).toFinset
  have hunit_ker : ∀ u ∉ T, χ (New.locIdele u (New.ideleAt u z)) = 1 := fun u hu ↦ by
    have hvu : Valued.v (z.val u) = 1 :=
      not_not.mp fun h ↦ hu (Finset.mem_union_right _ (by simpa using h))
    by_contra hne
    obtain ⟨v, hv, hne'⟩ := by simpa using hT₀ ⟨New.locIdele_mem_idelesUnitOff hvu, hne⟩
    exact hne' (New.ideleAt_locIdele_of_ne (by rintro rfl; exact hu (Finset.mem_union_left _ hv)) _)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun u hu ↦ by
    by_contra huT; exact hu (by simp [hunit_ker u huT])]
  let z_T : (New.𝔸f E)ˣ := ∏ u ∈ T, New.locIdele u (New.ideleAt u z)
  have hdiff_unit : z⁻¹ * z_T ∈ New.idelesUnitOff (K := E) ∅ := by
    rw [New.mem_idelesUnitOff]; intro u _
    change Valued.v (New.ideleAt u (z⁻¹ * z_T)).val = 1
    rw [map_mul, map_inv, New.ideleAt_prod_locIdele]; split_ifs with hu
    · simp
    · rw [mul_one, Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one]
      exact not_not.mp fun h ↦ hu (Finset.mem_union_right _ (by simpa [New.ideleAt] using h))
  have hdiff_ker : z⁻¹ * z_T ∈ χ.ker := by
    by_contra hnot
    obtain ⟨v, hv, hne⟩ := by simpa using hT₀ ⟨hdiff_unit, hnot⟩
    exact hne (by dsimp only [z_T]; rw [New.ideleAt_prod_locIdele]; simp only [T, Finset.mem_union, hv, true_or, ↓reduceIte, inv_mul_cancel])
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hdiff_ker
  rw [hdiff_ker]; simp [z_T, map_prod, Units.coe_prod, Finset.prod_inv_distrib]

lemma testFnAux_quatCentralTestFn_doubleCoset_eq_finprod {E : Type} [Field E] [NumberField E]
    (D : QuatAlg E) (K : Subgroup D.QuatAdelic)
    (φ : ∀ u : New.FinPlace E,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_loc : ∀ u : New.FinPlace E, Subgroup (GL (Fin 2) (New.LocField u)))
    (hmem_K : ∀ g : D.QuatAdelic, g ∈ K ↔
      ∀ u : New.FinPlace E, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ K_loc u)
    (hfin : ∀ g : D.QuatAdelic,
      {u : New.FinPlace E | Units.map (φ u).toMonoidHom (D.evalAt u g) ∉ K_loc u}.Finite)
    (hsurj : ∀ g_loc : ∀ u : New.FinPlace E, GL (Fin 2) (New.LocField u),
      {u : New.FinPlace E | g_loc u ∉ K_loc u}.Finite →
      ∃ g : D.QuatAdelic, ∀ u : New.FinPlace E,
        Units.map (φ u).toMonoidHom (D.evalAt u g) = g_loc u)
    (χ : (New.𝔸f E)ˣ →* ℂˣ) (hχ_open : IsOpen (χ.ker : Set (New.𝔸f E)ˣ))
    (hχ_K : ∀ z : (New.𝔸f E)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (s : Finset (New.FinPlace E)) (g_loc : ∀ u : New.FinPlace E, GL (Fin 2) (New.LocField u))
    (hsupp : ∀ u, u ∉ s → g_loc u = 1)
    (hscal : ∀ (u : New.FinPlace E) (z : (New.LocField u)ˣ),
      let Ku : Set (GL (Fin 2) (New.LocField u)) := K_loc u
      scalar (Fin 2) z * g_loc u ∈ Ku * {g_loc u} * Ku → scalar (Fin 2) z ∈ K_loc u)
    (a : MonoidAlgebra ℂ D.QuatAdelic)
    (ha : ∀ q : D.QuatAdelic ⧸ K, New.Variety.cosetFn K a q =
      open scoped Classical in
      let KS : Set D.QuatAdelic := K
      if q.out ∈ KS * {quatFinProd D φ s g_loc} * KS then 1 else 0)
    (g : D.QuatAdelic) :
    quatCentralTestFn D K χ a g =
      ∏ᶠ u : New.FinPlace E, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (K_loc u)
        (g_loc u) (Units.map (φ u).toMonoidHom (D.evalAt u g)) := by
  classical
  let proj : ∀ u, D.QuatAdelic →* GL (Fin 2) (New.LocField u) := fun u ↦
    (Units.map (φ u).toMonoidHom).comp (D.evalAt u)
  let g₀ : D.QuatAdelic := quatFinProd D φ s g_loc
  let KS : Set D.QuatAdelic := K
  let KL : ∀ u, Set (GL (Fin 2) (New.LocField u)) := fun u ↦ K_loc u
  have hg₀_proj : ∀ u, proj u g₀ = g_loc u := fun u ↦ by
    change Units.map (φ u).toMonoidHom (D.evalAt u (quatFinProd D φ s g_loc)) = g_loc u
    rw [evalAt_quatFinProd]; split_ifs with hu <;> [rfl; exact (hsupp u hu).symm]
  have hcoset_eq : ∀ y : D.QuatAdelic,
      New.Variety.cosetFn K a (QuotientGroup.mk y : D.QuatAdelic ⧸ K) =
        if y ∈ KS * {g₀} * KS then 1 else 0 := fun y ↦ by
    rw [ha]; dsimp only [g₀, KS]
    have hk : (QuotientGroup.mk y : D.QuatAdelic ⧸ K).out⁻¹ * y ∈ K :=
      QuotientGroup.eq.mp (Quotient.out_eq _)
    have hiff : (QuotientGroup.mk y : D.QuatAdelic ⧸ K).out ∈ KS * {g₀} * KS ↔
        y ∈ KS * {g₀} * KS := by
      rw [← testFnAux_doubleCoset_right_cancel (g₀ := g₀) hk, mul_assoc, mul_inv_cancel_left]
    exact if_congr hiff rfl rfl
  have hloc_triv : ∀ u (s_u : (New.LocField u)ˣ),
      scalar (Fin 2) s_u ∈ K_loc u → χ (New.locIdele u s_u) = 1 := fun u s_u hs_u ↦ by
    refine hχ_K _ ((hmem_K _).mpr fun w ↦ ?_)
    change proj w (D.scalarAdelic (New.locIdele u s_u)) ∈ K_loc w
    simp only [proj, MonoidHom.comp_apply, testFnAux_proj_scalarAdelic]
    by_cases hw : w = u
    · subst hw; simpa using hs_u
    · simp [New.ideleAt_locIdele_of_ne hw, one_mem]
  have hproj_mem : ∀ u (z : (New.𝔸f E)ˣ),
      (D.scalarAdelic z)⁻¹ * g ∈ KS * {g₀} * KS →
      (scalar (Fin 2) (New.ideleAt u z))⁻¹ * proj u g ∈ KL u * {g_loc u} * KL u := by
    intro u z hz; obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := testFnAux_mem_doubleCoset.mp hz
    have h1 := congrArg (proj u) h
    simp only [map_mul, map_inv, proj, MonoidHom.comp_apply, testFnAux_proj_scalarAdelic] at h1
    rw [show Units.map (φ u).toMonoidHom (D.evalAt u g₀) = g_loc u from hg₀_proj u] at h1
    exact testFnAux_mem_doubleCoset.mpr ⟨proj u k₁, (hmem_K k₁).mp hk₁ u, proj u k₂, (hmem_K k₂).mp hk₂ u, h1⟩
  have huniq : ∀ z₁ z₂ : (New.𝔸f E)ˣ,
      (D.scalarAdelic z₁)⁻¹ * g ∈ KS * {g₀} * KS →
      (D.scalarAdelic z₂)⁻¹ * g ∈ KS * {g₀} * KS →
      D.scalarAdelic (z₂⁻¹ * z₁) ∈ K := fun z₁ z₂ hz₁ hz₂ ↦ (hmem_K _).mpr fun u ↦ by
    change proj u (D.scalarAdelic (z₂⁻¹ * z₁)) ∈ K_loc u
    simp only [proj, MonoidHom.comp_apply, testFnAux_proj_scalarAdelic]
    refine hscal u _ (testFnAux_doubleCoset_scalar_shift (hproj_mem u z₁ hz₁) ?_)
    have heq : scalar (Fin 2) (New.ideleAt u (z₂⁻¹ * z₁)) *
          ((scalar (Fin 2) (New.ideleAt u z₁))⁻¹ * proj u g) =
        (scalar (Fin 2) (New.ideleAt u z₂))⁻¹ * proj u g := by
      simp only [map_mul, map_inv]; group
    rw [heq]; exact hproj_mem u z₂ hz₂
  have hmulSupp : (Function.mulSupport fun u : New.FinPlace E ↦
      localDoubleCosetTestFn (χ.comp (New.locIdele u)) (K_loc u) (g_loc u) (proj u g)).Finite := by
    refine ((hfin g).union s.finite_toSet).subset fun u hu ↦ by_contra fun hnot ↦ ?_
    have hgu : proj u g ∈ K_loc u := not_not.mp fun h ↦ hnot (Or.inl h)
    have hg_one : g_loc u = 1 := hsupp u fun h ↦ hnot (Or.inr h)
    have hex : ∃ z : (New.LocField u)ˣ, (scalar (Fin 2) z)⁻¹ * proj u g ∈
        KL u * {g_loc u} * KL u :=
      ⟨1, testFnAux_mem_doubleCoset.mpr ⟨proj u g, hgu, 1, one_mem _, by simp [hg_one]⟩⟩
    rw [Function.mem_mulSupport] at hu; apply hu
    have hsc : scalar (Fin 2) hex.choose ∈ K_loc u := by
      obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := testFnAux_mem_doubleCoset.mp hex.choose_spec
      have h' : (scalar (Fin 2) hex.choose)⁻¹ * proj u g = k₁ * k₂ := by rw [h, hg_one, mul_one]
      rw [show scalar (Fin 2) hex.choose = proj u g * (k₁ * k₂)⁻¹ by rw [← h']; group]
      exact mul_mem hgu (inv_mem (mul_mem hk₁ hk₂))
    dsimp only [localDoubleCosetTestFn]
    split_ifs
    · rw [MonoidHom.comp_apply, hloc_triv u _ hsc, Units.val_one, inv_one]
    · exact absurd hex ‹_›
  by_cases hglob : ∃ z : (New.𝔸f E)ˣ, (D.scalarAdelic z)⁻¹ * g ∈ KS * {g₀} * KS
  · obtain ⟨z₀, hz₀⟩ := hglob
    let q₀ : D.QuatAdelic ⧸ K := QuotientGroup.mk ((D.scalarAdelic z₀)⁻¹ * g)
    have hsum_single : quatCentralTestFn D K χ a g = (χ z₀ : ℂ)⁻¹ := by
      dsimp only [quatCentralTestFn]; rw [finsum_eq_single _ q₀]
      · have hex : ∃ z, (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ * g) : D.QuatAdelic ⧸ K) = q₀ := ⟨z₀, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hk_mem : ((D.scalarAdelic z₀)⁻¹ * g)⁻¹ * ((D.scalarAdelic hex.choose)⁻¹ * g) ∈ K :=
          QuotientGroup.eq.mp hex.choose_spec.symm
        have hch_mem : (D.scalarAdelic hex.choose)⁻¹ * g ∈ KS * {g₀} * KS := by
          have hz₀' : (D.scalarAdelic z₀)⁻¹ * g ∈ (K : Set D.QuatAdelic) * {g₀} * (K : Set D.QuatAdelic) := hz₀
          rw [← (testFnAux_doubleCoset_right_cancel (g₀ := g₀) hk_mem)] at hz₀'
          rw [← mul_assoc ((D.scalarAdelic z₀)⁻¹ * g), mul_inv_cancel, one_mul] at hz₀'
          exact hz₀'
        have hχ_eq : χ hex.choose = χ z₀ := by
          have h1 := hχ_K _ (huniq hex.choose z₀ hch_mem hz₀)
          rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1.symm
        have hcos0 : New.Variety.cosetFn K a q₀ = 1 := by
          dsimp only [q₀]; rw [hcoset_eq]; split_ifs; rfl
        rw [hcos0, one_mul, hχ_eq]
      · intro q hq
        by_cases hq_ex : ∃ z, (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ * g) : D.QuatAdelic ⧸ K) = q
        · simp only [hq_ex, ↓reduceDIte]
          by_cases hcos : New.Variety.cosetFn K a q = 0
          · simp [hcos]
          · exfalso; apply hq; obtain ⟨z₁, hz₁⟩ := hq_ex
            rw [← hz₁, hcoset_eq] at hcos
            have hz₁_mem : (D.scalarAdelic z₁)⁻¹ * g ∈ KS * {g₀} * KS :=
              by_contra fun hn ↦ hcos (ite_eq_right_iff.mpr fun h ↦ absurd h hn)
            rw [← hz₁]; symm; apply QuotientGroup.eq.mpr
            have heq : ((D.scalarAdelic z₀)⁻¹ * g)⁻¹ * ((D.scalarAdelic z₁)⁻¹ * g) =
                D.scalarAdelic (z₁⁻¹ * z₀) := by
              calc ((D.scalarAdelic z₀)⁻¹ * g)⁻¹ * ((D.scalarAdelic z₁)⁻¹ * g)
                  = g⁻¹ * (D.scalarAdelic z₀ * (D.scalarAdelic z₁)⁻¹) * g := by group
                _ = g⁻¹ * D.scalarAdelic (z₀ * z₁⁻¹) * g := by rw [map_mul, map_inv]
                _ = D.scalarAdelic (z₁⁻¹ * z₀) := by
                  rw [mul_comm z₀ z₁⁻¹, mul_assoc,
                    show D.scalarAdelic (z₁⁻¹ * z₀) * g = g * D.scalarAdelic (z₁⁻¹ * z₀) from
                      Units.ext (QuaternionAlgebra.coe_commutes (z₁⁻¹ * z₀).val g.val)]; group
            rw [heq]; exact huniq z₀ z₁ hz₀ hz₁_mem
        · simp [hq_ex]
    rw [hsum_single]
    change (χ z₀ : ℂ)⁻¹ = ∏ᶠ u : New.FinPlace E,
      localDoubleCosetTestFn (χ.comp (New.locIdele u)) (K_loc u) (g_loc u) (proj u g)
    have hproj_mem' : ∀ u, (scalar (Fin 2) (New.ideleAt u z₀))⁻¹ * proj u g ∈
        (K_loc u : Set (GL (Fin 2) (New.LocField u))) * {g_loc u} *
          (K_loc u : Set (GL (Fin 2) (New.LocField u))) := fun u ↦ hproj_mem u z₀ hz₀
    simp_rw [fun u ↦ localDoubleCosetTestFn_eq_of_mem (χ.comp (New.locIdele u)) (K_loc u) (g_loc u)
      (fun s_u _ hy hsy ↦ hloc_triv u s_u (hscal u s_u (testFnAux_doubleCoset_scalar_shift hy hsy)))
      (hproj_mem' u)]
    exact (testFnAux_finprod_chi_locIdele χ hχ_open z₀).symm
  · have hlhs_zero : quatCentralTestFn D K χ a g = 0 := by
      dsimp only [quatCentralTestFn]
      refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
      split_ifs with hq_ex
      · obtain ⟨z, rfl⟩ := hq_ex
        rw [hcoset_eq]; split_ifs with hm
        · exact absurd ⟨z, hm⟩ hglob
        · exact zero_mul _
      · exact mul_zero _
    rw [hlhs_zero]
    have hex_zero : ∃ u, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (K_loc u)
        (g_loc u) (proj u g) = 0 := by
      by_contra hne_zero; push Not at hne_zero
      have hloc_ex : ∀ u, ∃ z_u, (scalar (Fin 2) z_u)⁻¹ * proj u g ∈ KL u * {g_loc u} * KL u :=
        fun u ↦ exists_of_localDoubleCosetTestFn_ne_zero (hne_zero u)
      let Bad := s ∪ (hfin g).toFinset
      let z_loc : ∀ u, (New.LocField u)ˣ := fun u ↦ if u ∈ Bad then (hloc_ex u).choose else 1
      let z := ∏ u ∈ Bad, New.locIdele u (z_loc u)
      have hz_at : ∀ u, New.ideleAt u z = z_loc u := fun u ↦ by
        simp only [z, New.ideleAt_prod_locIdele]; split_ifs with hu <;> simp [z_loc, hu]
      have hdecomp : ∀ u, ∃ k₁ ∈ K_loc u, ∃ k₂ ∈ K_loc u,
          (scalar (Fin 2) (z_loc u))⁻¹ * proj u g = k₁ * g_loc u * k₂ := fun u ↦ by
        by_cases hu : u ∈ Bad
        · obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := testFnAux_mem_doubleCoset.mp (hloc_ex u).choose_spec
          refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩; simpa [z_loc, hu] using h
        · have hgu : proj u g ∈ K_loc u :=
            not_not.mp fun h ↦ hu (Finset.mem_union_right _ (by simpa [proj] using h))
          exact ⟨proj u g, hgu, 1, one_mem _, by
            simp [z_loc, hu, hsupp u (fun h ↦ hu (Finset.mem_union_left _ h))]⟩
      choose k₁_loc hk₁_loc k₂_loc hk₂_loc hk_eq using hdecomp
      obtain ⟨k₁, hk₁⟩ := hsurj k₁_loc (by simp [hk₁_loc])
      obtain ⟨k₂, hk₂⟩ := hsurj k₂_loc (by simp [hk₂_loc])
      have hglob_eq : (D.scalarAdelic z)⁻¹ * g = k₁ * g₀ * k₂ := by
        have hev : ∀ u, D.evalAt u ((D.scalarAdelic z)⁻¹ * g) = D.evalAt u (k₁ * g₀ * k₂) := fun u ↦
          Units.ext ((φ u).injective (congrArg Units.val (by
            change proj u ((D.scalarAdelic z)⁻¹ * g) = proj u (k₁ * g₀ * k₂)
            simp only [map_mul, map_inv, proj, MonoidHom.comp_apply, testFnAux_proj_scalarAdelic, hz_at,
              show Units.map (φ u).toMonoidHom (D.evalAt u g₀) = g_loc u from hg₀_proj u,
              hk₁ u, hk₂ u]
            exact hk_eq u)))
        refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;> (ext1 u; first
          | exact congrArg (fun x : (D.atFinPlace u)ˣ ↦ x.val.re) (hev u)
          | exact congrArg (fun x : (D.atFinPlace u)ˣ ↦ x.val.imI) (hev u)
          | exact congrArg (fun x : (D.atFinPlace u)ˣ ↦ x.val.imJ) (hev u)
          | exact congrArg (fun x : (D.atFinPlace u)ˣ ↦ x.val.imK) (hev u))
      exact hglob ⟨z, testFnAux_mem_doubleCoset.mpr ⟨k₁, (hmem_K k₁).mpr fun u ↦ (hk₁ u).symm ▸ hk₁_loc u,
        k₂, (hmem_K k₂).mpr fun u ↦ (hk₂ u).symm ▸ hk₂_loc u, hglob_eq⟩⟩
    obtain ⟨u₀, hu₀⟩ := hex_zero
    change 0 = ∏ᶠ u : New.FinPlace E,
      localDoubleCosetTestFn (χ.comp (New.locIdele u)) (K_loc u) (g_loc u) (proj u g)
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hmulSupp.toFinset ∪ {u₀})
        (fun u hu ↦ Finset.mem_union_left _ (hmulSupp.mem_toFinset.mpr hu)),
      Finset.prod_eq_zero (Finset.mem_union_right _ (Finset.mem_singleton_self u₀)) hu₀]

end TestFnAux1
end Lib.HilbertGalois.BaseChange
