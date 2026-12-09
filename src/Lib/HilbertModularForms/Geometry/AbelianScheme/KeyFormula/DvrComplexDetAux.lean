module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldComplexDet
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Auxiliary Smith Normal Form Decomposition for DVR Complex Determinants

1. `detBasisVec`, `detBasisVec_ne_zero`, `detBasisVec_change_of_basis`,
   `detBasisVec_baseChange_unit`.
2. `linearIndependent_tmul_of_linearIndependent`: over a domain `V` with fraction field `K`,
   linear independence in a free `V`-module persists in `K ⊗[V] M`.
3. `snf_torsion_length`: for `B^k ≤ Z^k ≤ C^k` over a DVR `V`, SNF produces `H^k_{tors}` of
   length `Ring.ord V (∏ i, a i)` and an explicit `V`-basis of `H^k_{free} = H^k / H^k_{tors}`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Top Exterior Power Basis Vectors and Base Change Linear Independence -/

/-- The basis vector of `detLine K M` attached to a `Fin r`-indexed `K`-basis `b`. -/
def detBasisVec {K M : Type} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}
    (b : Module.Basis (Fin r) K M) : detLine K M :=
  exteriorPowerCongr K M (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
    (exteriorPower.ιMulti K r b)

lemma detBasisVec_ne_zero {K M : Type} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}
    (b : Module.Basis (Fin r) K M) : detBasisVec b ≠ 0 := by
  intro h
  have h0 : exteriorPower.ιMulti K r b = 0 :=
    (exteriorPowerCongr K M (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin] :
      r = Module.finrank K M)).injective (by rw [map_zero]; exact h)
  have h1 := congrArg b.exteriorPowerTopEquiv h0
  rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_self, map_zero] at h1
  exact one_ne_zero h1

lemma detBasisVec_change_of_basis {K M : Type} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}
    (b₁ b₂ : Module.Basis (Fin r) K M) :
    detBasisVec b₂ = b₁.det b₂ • detBasisVec b₁ := by
  dsimp only [detBasisVec]
  rw [b₁.exteriorPower_ιMulti_eq_det_smul b₂, map_smul]

/-- Changing a `V`-basis of a free `V`-module scales `detBasisVec` over `K` by a unit of `V`. -/
lemma detBasisVec_baseChange_unit {V K M : Type} [CommRing V] [IsDomain V] [Field K]
    [Algebra V K] [AddCommGroup M] [Module V M] {r : ℕ}
    (b₁ b₂ : Module.Basis (Fin r) V M) :
    ∃ u : Vˣ, detBasisVec (b₂.baseChange K) =
      algebraMap V K (u : V) • detBasisVec (b₁.baseChange K) := by
  have hu : IsUnit (b₁.det b₂) := by
    refine isUnit_iff_exists_inv.mpr ⟨b₂.det b₁, ?_⟩
    rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  refine ⟨hu.unit, ?_⟩
  rw [detBasisVec_change_of_basis (b₁.baseChange K) (b₂.baseChange K)]
  congr 1
  rw [IsUnit.unit_spec, Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1; ext i j
  simp [Module.Basis.toMatrix_apply, Algebra.smul_def]

/-- Over a domain `V` with fraction field `K`, `m ↦ 1 ⊗ₜ m` is injective on any finite free
`V`-module. -/
lemma tmul_one_injective_of_basis {V K M : Type} [CommRing V] [IsDomain V] [Field K]
    [Algebra V K] [IsFractionRing V K] [AddCommGroup M] [Module V M] {r : ℕ}
    (b : Module.Basis (Fin r) V M) :
    Function.Injective (fun m : M ↦ (1 : K) ⊗ₜ[V] m) := by
  intro m₁ m₂ h
  apply b.ext_elem; intro j
  apply IsFractionRing.injective V K
  have h1 := congrArg (fun x ↦ (b.baseChange K).repr x j) h
  simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using h1

/-- Linear independence of a finite family in a free `V`-module persists after tensoring with the
fraction field `K`. -/
lemma linearIndependent_tmul_of_basis {V K M : Type} [CommRing V] [IsDomain V] [Field K]
    [Algebra V K] [IsFractionRing V K] [AddCommGroup M] [Module V M] {r n : ℕ}
    (b : Module.Basis (Fin r) V M) {v : Fin n → M} (hv : LinearIndependent V v) :
    LinearIndependent K (fun i : Fin n ↦ (1 : K) ⊗ₜ[V] v i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have hex : ∀ i : Fin n, ∃ p : V × nonZeroDivisors V,
      algebraMap V K (p.2 : V) * c i = algebraMap V K p.1 := fun i ↦ by
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (nonZeroDivisors V) (c i)
    exact ⟨⟨p, s⟩, by rw [mul_comm]; exact hps⟩
  choose p hp using hex
  let S : V := ∏ i : Fin n, ((p i).2 : V)
  have hS_ne : S ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (p i).2.2
  have hS_K : algebraMap V K S ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hS_ne
  let d : Fin n → V := fun i ↦
    (∏ j ∈ Finset.univ.erase i, ((p j).2 : V)) * (p i).1
  have hSc (i : Fin n) : algebraMap V K S * c i = algebraMap V K (d i) := by
    have hsplit : S = (∏ j ∈ Finset.univ.erase i, ((p j).2 : V)) * ((p i).2 : V) :=
      (Finset.prod_erase_mul Finset.univ (fun j ↦ ((p j).2 : V)) (Finset.mem_univ i)).symm
    rw [hsplit, map_mul, mul_assoc, hp i, ← map_mul]
  have hsumK : (1 : K) ⊗ₜ[V] (∑ i : Fin n, d i • v i) = 0 := by
    rw [TensorProduct.tmul_sum]
    have h0 : algebraMap V K S • (∑ i : Fin n, c i • ((1 : K) ⊗ₜ[V] v i)) = 0 := by
      rw [hc, smul_zero]
    rw [Finset.smul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, hSc i, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsumV : ∑ i : Fin n, d i • v i = 0 :=
    tmul_one_injective_of_basis b (hsumK.trans (TensorProduct.tmul_zero _ _).symm)
  have hd0 : d i₀ = 0 := Fintype.linearIndependent_iff.mp hv d hsumV i₀
  have hSc0 : algebraMap V K S * c i₀ = 0 := by rw [hSc i₀, hd0, map_zero]
  exact (mul_eq_zero.mp hSc0).resolve_left hS_K

/-! ### 2. Smith Normal Form Cohomology Decomposition over a DVR -/

section SNF

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {N : ℕ} (C : BoundedComplex V N)

/-- Torsion-free quotient `H^k_{free} := H^k(C) ⧸ Submodule.torsion V (H^k(C))`. -/
abbrev BoundedComplex.HFree (k : ℕ) : Type :=
  C.H k ⧸ Submodule.torsion V (C.H k)

/-- Product of quotient modules `(M₁ × M₂) ⧸ (S₁ × S₂) ≃ₗ (M₁ ⧸ S₁) × (M₂ ⧸ S₂)`. -/
def quotientProdEquiv {R M₁ M₂ : Type} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (S₁ : Submodule R M₁) (S₂ : Submodule R M₂) :
    ((M₁ × M₂) ⧸ S₁.prod S₂) ≃ₗ[R] (M₁ ⧸ S₁) × (M₂ ⧸ S₂) := by
  let f : M₁ × M₂ →ₗ[R] (M₁ ⧸ S₁) × (M₂ ⧸ S₂) := S₁.mkQ.prodMap S₂.mkQ
  have hker : LinearMap.ker f = S₁.prod S₂ := by
    ext ⟨x, y⟩
    simp [f]
  have hsurj : Function.Surjective f := fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S₁ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S₂ q₂
    exact ⟨(x, y), rfl⟩
  exact (Submodule.quotEquivOfEq (S₁.prod S₂) (LinearMap.ker f) hker.symm).trans
    (f.quotKerEquivOfSurjective hsurj)

/-- Pi of quotient modules `(∀ i, M i) ⧸ Submodule.pi univ S ≃ₗ ∀ i, M i ⧸ S i`. -/
def quotientPiEquiv {R ι : Type} [CommRing R] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (S : ∀ i, Submodule R (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ S) ≃ₗ[R] ∀ i, M i ⧸ S i := by
  let f : (∀ i, M i) →ₗ[R] ∀ i, M i ⧸ S i := LinearMap.pi fun i ↦ (S i).mkQ.comp (LinearMap.proj i)
  have hker : LinearMap.ker f = Submodule.pi Set.univ S := by
    ext x
    simp [f, LinearMap.mem_ker, funext_iff, Submodule.mem_pi, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective f := fun q ↦ by
    choose x hx using fun i ↦ Submodule.Quotient.mk_surjective (S i) (q i)
    exact ⟨x, funext hx⟩
  exact (Submodule.quotEquivOfEq (Submodule.pi Set.univ S) (LinearMap.ker f) hker.symm).trans
    (f.quotKerEquivOfSurjective hsurj)

/-- Explicit SNF decomposition of `H^k(C)` for `B^k ≤ Z^k ≤ C^k`. -/
def snfCohomologyEquiv {k n o : ℕ} (hno : n ≤ o)
    (bZ : Module.Basis (Fin o) V (C.Z k)) (bB : Module.Basis (Fin n) V (C.B k))
    (a : Fin n → V)
    (hsnf : ∀ i : Fin n, (bB i : C.obj k) = a i • (bZ (Fin.castLE hno i) : C.obj k)) :
    C.H k ≃ₗ[V] (∀ i : Fin n, V ⧸ Ideal.span {a i}) × (Fin (o - n) → V) := by
  let eIdx : Fin n ⊕ Fin (o - n) ≃ Fin o :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hno))
  let eZ : C.Z k ≃ₗ[V] (Fin n → V) × (Fin (o - n) → V) :=
    (bZ.equivFun.trans (LinearEquiv.funCongrLeft V V eIdx)).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin (o - n)) V V)
  let S₁ : Submodule V (Fin n → V) := Submodule.pi Set.univ fun i ↦ Ideal.span {a i}
  have hmap : (C.BInZ k).map eZ.toLinearMap = S₁.prod ⊥ := by
    ext ⟨v₁, v₂⟩
    rw [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot]
    constructor
    · rintro ⟨z, hz, hze⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hze
      obtain ⟨c, hc⟩ := bB.mem_submodule_iff.mp (show (z : C.obj k) ∈ C.B k from hz)
      have hz_eq : z = ∑ i : Fin n, (c i * a i) • bZ (Fin.castLE hno i) := by
        apply Subtype.ext
        rw [hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp only [Submodule.coe_sum, Submodule.coe_smul, hsnf, smul_smul]
      refine ⟨fun i _ ↦ Ideal.mem_span_singleton.mpr ⟨c i, ?_⟩, funext fun j ↦ ?_⟩
      · have hi : eIdx (Sum.inl i) = Fin.castLE hno i := by ext; simp [eIdx]
        change bZ.equivFun z (eIdx (Sum.inl i)) = a i * c i
        rw [hi, hz_eq, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro l _ hli
          simp [hli]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · have hj : eIdx (Sum.inr j) = finCongr (Nat.add_sub_cancel' hno) (Fin.natAdd n j) := by
          ext; simp [eIdx]
        change bZ.equivFun z (eIdx (Sum.inr j)) = 0
        rw [hj, hz_eq, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : Fin.castLE hno i ≠ Fin.cast (Nat.add_sub_cancel' hno) (Fin.natAdd n j) :=
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [hne]
    · rintro ⟨hv₁, rfl⟩
      have hv₁' : ∀ i, ∃ c, v₁ i = a i * c := fun i ↦
        Ideal.mem_span_singleton.mp (hv₁ i (Set.mem_univ i))
      choose c hc using hv₁'
      refine ⟨∑ i : Fin n, c i • C.BToZ k (bB i), ?_, ?_⟩
      · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bB i).2
      · ext i
        · have hi : eIdx (Sum.inl i) = Fin.castLE hno i := by ext; simp [eIdx]
          have hBToZ (l : Fin n) : C.BToZ k (bB l) = a l • bZ (Fin.castLE hno l) :=
            Subtype.ext (hsnf l)
          change bZ.equivFun (∑ l : Fin n, c l • C.BToZ k (bB l)) (eIdx (Sum.inl i)) = v₁ i
          rw [hi, map_sum, Finset.sum_apply]
          simp only [hBToZ, map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single i]
          · simp [hc i, mul_comm]
          · intro l _ hli
            simp [hli]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        · have hj : eIdx (Sum.inr i) = finCongr (Nat.add_sub_cancel' hno) (Fin.natAdd n i) := by
            ext; simp [eIdx]
          have hBToZ (l : Fin n) : C.BToZ k (bB l) = a l • bZ (Fin.castLE hno l) :=
            Subtype.ext (hsnf l)
          change bZ.equivFun (∑ l : Fin n, c l • C.BToZ k (bB l)) (eIdx (Sum.inr i)) = 0
          rw [hj, map_sum, Finset.sum_apply]
          simp only [hBToZ, map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hne : Fin.castLE hno l ≠ Fin.cast (Nat.add_sub_cancel' hno) (Fin.natAdd n i) :=
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          simp [hne]
  exact (Submodule.Quotient.equiv (C.BInZ k) (S₁.prod ⊥) eZ hmap).trans <|
    (quotientProdEquiv S₁ ⊥).trans <|
      (quotientPiEquiv (fun i ↦ (Ideal.span {a i} : Submodule V V))).prodCongr
        (Submodule.quotEquivOfEqBot ⊥ rfl)

theorem snf_torsion_length {k n o : ℕ} (hno : n ≤ o)
    (bZ : Module.Basis (Fin o) V (C.Z k)) (bB : Module.Basis (Fin n) V (C.B k))
    (a : Fin n → V)
    (hsnf : ∀ i : Fin n, (bB i : C.obj k) = a i • (bZ (Fin.castLE hno i) : C.obj k)) :
    (∀ i, a i ≠ 0) ∧
    Module.length V (Submodule.torsion V (C.H k)) = Ring.ord V (∏ i : Fin n, a i) ∧
    ∃ bH : Module.Basis (Fin (o - n)) V (C.HFree (V := V) k),
      ∀ j : Fin (o - n),
        bH j = (Submodule.torsion V (C.H k)).mkQ
          ((C.BInZ k).mkQ (bZ (finCongr (Nat.add_sub_cancel' hno) (Fin.natAdd n j)))) := by
  have ha_ne : ∀ i : Fin n, a i ≠ 0 := fun i hi ↦ by
    apply bB.ne_zero i
    apply Subtype.ext
    rw [hsnf i, hi, zero_smul]; rfl
  let eH := snfCohomologyEquiv C hno bZ bB a hsnf
  let T := ∀ i : Fin n, V ⧸ Ideal.span {a i}
  let F := Fin (o - n) → V
  have hT_tors : ∀ x : T, ∃ r ∈ nonZeroDivisors V, r • x = 0 := fun x ↦ by
    refine ⟨∏ i : Fin n, a i,
      mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i), ?_⟩
    ext i
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x i)
    rw [Pi.smul_apply, Pi.zero_apply, ← hv, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) v
  have htors_map : (Submodule.torsion V (C.H k)).map eH.toLinearMap = (⊤ : Submodule V T).prod ⊥ := by
    ext ⟨t, f⟩
    simp only [Submodule.mem_map, Submodule.mem_torsion_iff, Submodule.mem_prod, Submodule.mem_top,
      true_and, Submodule.mem_bot]
    constructor
    · rintro ⟨x, ⟨r, hr⟩, hxe⟩
      have hr' : (r : V) • x = 0 := hr
      have hrf : (r : V) • f = 0 :=
        congrArg (fun p : T × F ↦ p.2)
          (by rw [← hxe, ← map_smul, hr', map_zero] : (r : V) • (t, f) = 0)
      ext j
      exact (smul_eq_zero.mp (congrFun hrf j)).resolve_left (nonZeroDivisors.ne_zero r.2)
    · rintro rfl
      obtain ⟨r, hr, hrt⟩ := hT_tors t
      refine ⟨eH.symm (t, 0), ⟨⟨r, hr⟩, ?_⟩, eH.apply_symm_apply _⟩
      change r • eH.symm (t, 0) = 0
      apply eH.injective
      rw [map_smul, map_zero, eH.apply_symm_apply]
      exact Prod.ext hrt (smul_zero _)
  let eTors : Submodule.torsion V (C.H k) ≃ₗ[V] T :=
    (eH.submoduleMap (Submodule.torsion V (C.H k))).trans <|
      (LinearEquiv.ofEq _ _ htors_map).trans
        { toFun := fun p ↦ p.1.1
          invFun := fun t ↦ ⟨(t, 0), trivial, rfl⟩
          left_inv := fun ⟨⟨t, f⟩, ⟨_, hf⟩⟩ ↦ Subtype.ext (Prod.ext rfl hf.symm)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
  have hlen : Module.length V (Submodule.torsion V (C.H k)) = Ring.ord V (∏ i : Fin n, a i) := by
    rw [eTors.length_eq, Module.length_pi_of_fintype,
      TauCeti.Ring.ord_prod fun i _ ↦ mem_nonZeroDivisors_of_ne_zero (ha_ne i)]
    rfl
  let eFree : C.HFree (V := V) k ≃ₗ[V] F :=
    (Submodule.Quotient.equiv _ _ eH htors_map).trans <|
      (quotientProdEquiv (⊤ : Submodule V T) (⊥ : Submodule V F)).trans <|
        { toFun := fun p ↦ Submodule.quotEquivOfEqBot ⊥ rfl p.2
          invFun := fun f ↦ (0, (Submodule.quotEquivOfEqBot ⊥ rfl).symm f)
          left_inv := fun ⟨q, _⟩ ↦ by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            refine Prod.ext ?_ (by simp)
            exact ((Submodule.Quotient.mk_eq_zero (⊤ : Submodule V T)).mpr trivial).symm
          right_inv := fun _ ↦ by simp
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
  let bH : Module.Basis (Fin (o - n)) V (C.HFree (V := V) k) :=
    (Pi.basisFun V (Fin (o - n))).map eFree.symm
  refine ⟨ha_ne, hlen, bH, fun j ↦ ?_⟩
  apply eFree.injective
  simp only [bH, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  ext l; symm
  change (bZ.repr (bZ (finCongr (Nat.add_sub_cancel' hno) (Fin.natAdd n j))))
      (finCongr (Nat.add_sub_cancel' hno) (finSumFinEquiv (Sum.inr l))) =
    Pi.single (M := fun _ ↦ V) j (1 : V) l
  have hl : finCongr (Nat.add_sub_cancel' hno) (finSumFinEquiv (Sum.inr l)) =
      finCongr (Nat.add_sub_cancel' hno) (Fin.natAdd n l) := by ext; simp
  rw [hl, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl, Ne.symm hjl]

end SNF

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
