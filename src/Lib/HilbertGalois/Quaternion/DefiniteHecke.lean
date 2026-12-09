module

public import Lib.HilbertGalois.Quaternion.Existence
import Lib.HilbertGalois.Quaternion.ClassNumber
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Definite quaternionic modular forms: spaces, Petersson pairing, and Hecke preservation

* Central subgroups `centerUnits`, `centerUnitsIn`, stabilizers `cosetStab`, `stabProjCard`.
* Weight inner product `quatWeightInner`, Petersson pairing `definitePetersson`, test functions
  `IsQuatTestFn`, convolution `quatConvOp`/`quatConvLin`, and orbital term `quatOrbitalTerm`.
* `finiteDimensional_definiteQuatForms`, `definitePetersson_conj_symm`,
  `quatHeckeOp_mem_definiteQuatForms`, `quatHeckeT_comm`, `quatConvOp_mem_definiteQuatForms`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField ComplexConjugate

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Scalar embedding `Fˣ →* Dˣ` and the central subgroup `Fˣ ≤ Dˣ(F)`. -/
def QuatAlg.centerUnitsHom (D : QuatAlg F) : Fˣ →* D.Carrierˣ :=
  Units.map (algebraMap F D.Carrier).toMonoidHom
def QuatAlg.centerUnits (D : QuatAlg F) : Subgroup D.Carrierˣ := D.centerUnitsHom.range

instance QuatAlg.instNormal_centerUnits (D : QuatAlg F) : D.centerUnits.Normal where
  conj_mem := by
    rintro _ ⟨a, rfl⟩ g; refine ⟨a, Units.ext ?_⟩
    change algebraMap F D.Carrier a.val = g.val * algebraMap F D.Carrier a.val * g.inv
    rw [← Algebra.commutes, mul_assoc, Units.val_inv, mul_one]

/-- Central units `Fˣ` whose diagonal adelic image lies in `K`. -/
def QuatAlg.centerUnitsIn (D : QuatAlg F) (K : Subgroup D.QuatAdelic) : Subgroup D.Carrierˣ :=
  D.centerUnits ⊓ K.comap D.diagEmb

instance QuatAlg.instNormal_centerUnitsIn (D : QuatAlg F) (K : Subgroup D.QuatAdelic) :
    (D.centerUnitsIn K).Normal where
  conj_mem := by
    rintro γ ⟨⟨a, rfl⟩, hK⟩ g
    have hconj : g * D.centerUnitsHom a * g⁻¹ = D.centerUnitsHom a := by
      apply Units.ext
      change g.val * algebraMap F D.Carrier a.val * g.inv = algebraMap F D.Carrier a.val
      rw [← Algebra.commutes, mul_assoc, Units.val_inv, mul_one]
    rw [hconj]; exact ⟨⟨a, rfl⟩, hK⟩

/-- Stabilizer `Γ_g = Dˣ(F) ∩ g K g⁻¹` and projective stabilizer cardinality `#[Γ_g / (Γ_g ∩ Z_K)]`. -/
def QuatAlg.cosetStab (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) :
    Subgroup D.Carrierˣ := (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb
def QuatAlg.stabProjCard (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) : ℕ :=
  Nat.card (D.cosetStab K g ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K g))

/-- Explicit diagonal Hermitian weights `(n choose j)⁻¹ |τ(b)|^j` and inner product on
`QuatWeightSpace F w`. -/
def quatWeightDiag (D : QuatAlg F) (w : QuatWeight F)
    (idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) : ℝ :=
  ∏ τ : InfinitePlace F, ((Nat.choose (w.k τ - 2) (idx τ).1 : ℝ)⁻¹ * |realEmb τ D.b| ^ (idx τ).1)
def quatWeightInner (D : QuatAlg F) (w : QuatWeight F) (u v : QuatWeightSpace F w) : ℂ :=
  ∑ idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
    (quatWeightDiag D w idx : ℂ) * conj (u idx) * v idx

/-- Petersson inner product on definite quaternionic modular forms of parallel weight `k`. -/
def definitePetersson (D : QuatAlg F) (k : ℕ) (K : Subgroup D.QuatAdelic)
    (f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)) : ℂ :=
  ∑' q : QuatDoubleCoset D K,
    ((D.stabProjCard K q.out : ℝ)⁻¹ * (finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2) : ℂ) *
      quatWeightInner D (QuatWeight.parallel k) (f₁ q.out) (f₂ q.out)

/-- Predicate that a subgroup `K ≤ D.QuatAdelic` splits off its `v`-factor. -/
def IsLocalProductAt (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F) : Prop :=
  ∀ u ∈ K, D.singleQuatUnit v (D.evalAt v u) ∈ K

/-- Predicate that `φ : D.QuatAdelic → ℂ` is `K`-bi-invariant with finite `K`-coset support. -/
def IsQuatTestFn (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ) : Prop :=
  (∀ u ∈ K, ∀ g, φ (u * g) = φ g) ∧ (∀ u ∈ K, ∀ g, φ (g * u) = φ g) ∧
    Set.Finite {q : D.QuatAdelic ⧸ K | φ q.out ≠ 0}

/-- Convolution action `(φ · f)(g) = ∑_{q ∈ Dˣ(𝔸ᶠ)/K} φ(q.out) • f(g * q.out)` and its linear map. -/
def quatConvOp (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (φ : D.QuatAdelic → ℂ) (f : DefiniteQuatFn D w) : DefiniteQuatFn D w :=
  fun g ↦ ∑' q : D.QuatAdelic ⧸ K, φ q.out • f (g * q.out)
def quatConvLin (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    DefiniteQuatFn D w →ₗ[ℂ] DefiniteQuatFn D w where
  toFun := quatConvOp D w K φ
  map_add' f₁ f₂ := by
    ext g idx
    have hs (f : DefiniteQuatFn D w) :
        Summable (fun q : D.QuatAdelic ⧸ K ↦ φ q.out • f (g * q.out)) :=
      summable_of_ne_finset_zero (s := hφ.2.2.toFinset) fun q hq ↦ by
        simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
    simpa [quatConvOp, smul_add] using congrFun (Summable.tsum_add (hs f₁) (hs f₂)) idx
  map_smul' c f := by
    ext g idx
    have hfin : ∑' q : D.QuatAdelic ⧸ K, φ q.out • (c • f (g * q.out)) =
        c • ∑' q : D.QuatAdelic ⧸ K, φ q.out • f (g * q.out) := by
      rw [tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
            simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
          tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
            simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
          Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    simpa [quatConvOp] using congrFun hfin idx

/-- Orbital contribution of a conjugacy class `c` in `Dˣ(F) / Fˣ` to the trace of `φ`. -/
def quatOrbitalTerm (D : QuatAlg F) (k : ℕ) (K : Subgroup D.QuatAdelic)
    (φ : D.QuatAdelic → ℂ) (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) : ℂ :=
  ∑' q : QuatDoubleCoset D K, ((D.stabProjCard K q.out : ℂ)⁻¹) *
    ∑' γ : {x : D.Carrierˣ ⧸ D.centerUnitsIn K //
        ConjClasses.mk (QuotientGroup.map (D.centerUnitsIn K) D.centerUnits (MonoidHom.id _)
          inf_le_left x) = c},
      φ (q.out⁻¹ * D.diagEmb γ.1.out * q.out) *
        LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) γ.1.out)

omit [IsTotallyReal F] in
lemma quatDoubleCoset_eq_exists {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (g : D.QuatAdelic) : ∃ (γ : D.Carrierˣ) (u : K),
      g = D.diagEmb γ * (Quotient.mk (quatDoubleCosetSetoid D K) g).out * (u : D.QuatAdelic) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (quatDoubleCosetSetoid D K) g))

theorem finiteDimensional_definiteQuatForms (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic)) :
    FiniteDimensional ℂ (DefiniteQuatForms D w K) := by
  have : Finite (QuatDoubleCoset D K) := D.finite_quatDoubleCoset_of_definite hdef K hopen
  have : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  let eval : DefiniteQuatForms D w K →ₗ[ℂ] (QuatDoubleCoset D K → QuatWeightSpace F w) :=
    { toFun f q := f.1 q.out, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine FiniteDimensional.of_injective eval fun f₁ f₂ h ↦ Subtype.ext <| funext fun g ↦ ?_
  obtain ⟨γ, u, hg⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) g
  have h1 := congrFun h (Quotient.mk (quatDoubleCosetSetoid D K) g)
  dsimp [eval] at h1
  rw [hg, f₁.2.2.2 u u.2, f₁.2.2.1, f₂.2.2.2 u u.2, f₂.2.2.1, h1]

theorem definitePetersson_conj_symm (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (f₁ f₂ : DefiniteQuatFn D (QuatWeight.parallel k)) :
    conj (definitePetersson D k K f₁ f₂) = definitePetersson D k K f₂ f₁ := by
  have : Finite (QuatDoubleCoset D K) := D.finite_quatDoubleCoset_of_definite hdef K hopen
  have : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  simp only [definitePetersson, tsum_fintype, map_sum, map_mul, map_zpow₀, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  simp only [quatWeightInner, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

private instance instContinuousMulQuat {T : Type*} [CommRing T] [TopologicalSpace T]
    [IsTopologicalRing T] {c₁ c₂ c₃ : T} : ContinuousMul (QuaternionAlgebra T c₁ c₂ c₃) where
  continuous_mul := by
    rw [continuous_induced_rng]
    have hp : Continuous (QuaternionAlgebra.equivTuple c₁ c₂ c₃ :
        QuaternionAlgebra T c₁ c₂ c₃ → Fin 4 → T) := continuous_induced_dom
    have h0 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.re := (continuous_apply 0).comp hp
    have h1 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imI := (continuous_apply 1).comp hp
    have h2 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imJ := (continuous_apply 2).comp hp
    have h3 : Continuous fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ x.imK := (continuous_apply 3).comp hp
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).re; simp only [QuaternionAlgebra.re_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imI; simp only [QuaternionAlgebra.imI_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imJ; simp only [QuaternionAlgebra.imJ_mul]; fun_prop
    · change Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ (p.1 * p.2).imK; simp only [QuaternionAlgebra.imK_mul]; fun_prop

private lemma isLocallyConstant_finset_sum {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    (s : Finset ι) (f : ι → X → M) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsLocallyConstant.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsTotallyReal F] in
lemma finite_decompQuotient_quat {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (g : D.QuatAdelic) : Finite (DecompQuotient K K g) := by
  have : DiscreteTopology (D.QuatAdelic ⧸ K) := QuotientGroup.discreteTopology hopen
  have hdc : IsCompact (doubleCoset g (K : Set D.QuatAdelic) K) := (hcpt.mul isCompact_singleton).mul hcpt
  let img : Set (D.QuatAdelic ⧸ K) := (QuotientGroup.mk : D.QuatAdelic → _) '' doubleCoset g K K
  have : Finite img := (hdc.image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
  refine Finite.of_injective (fun v : DecompQuotient K K g ↦
    (⟨((v.out : D.QuatAdelic) * g : D.QuatAdelic),
      ⟨_, mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, by simp⟩, rfl⟩⟩ : img)) ?_
  exact fun v₁ v₂ h ↦ mk_out_mul_injective K K g (congrArg Subtype.val h)

open scoped Pointwise in
omit [IsTotallyReal F] in
private lemma quatHeckeOp_rightInv {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (g : D.QuatAdelic) {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ u ∈ K, ∀ x, f (x * u) = f x) (u : D.QuatAdelic) (hu : u ∈ K) (x : D.QuatAdelic) :
    quatHeckeOp g K f (x * u) = quatHeckeOp g K f x := by
  have : Finite (DecompQuotient K K g) := finite_decompQuotient_quat hopen hcpt g
  have : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : K)) _ _ fun v ↦ ?_
  let S := (ConjAct.toConjAct g • K).subgroupOf K
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul S (⟨u, hu⟩ * v.out)
  have hmk : (QuotientGroup.mk (s := S) (⟨u, hu⟩ * v.out) : DecompQuotient K K g) = (⟨u, hu⟩ : K) • v := by
    change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := S) v.out : DecompQuotient K K g) = _
    rw [QuotientGroup.out_eq']
  rw [hmk] at hn
  have hout : (((⟨u, hu⟩ : K) • v).out : D.QuatAdelic) = u * (v.out : D.QuatAdelic) * n := by
    simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
  rw [MulAction.toPerm_apply, show x * (((((⟨u, hu⟩ : K) • v).out : D.QuatAdelic) * g)) =
      (x * u * ((v.out : D.QuatAdelic) * g)) * (g⁻¹ * (n : D.QuatAdelic) * g) by rw [hout]; group]
  exact (hf _ (conj_mem_of_stabilizer g n) _).symm

omit [IsTotallyReal F] in
theorem quatHeckeOp_mem_definiteQuatForms (D : QuatAlg F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    {f : DefiniteQuatFn D w} (hf : f ∈ DefiniteQuatForms D w K) :
    quatHeckeOp g K f ∈ DefiniteQuatForms D w K := by
  have : Finite (DecompQuotient K K g) := finite_decompQuotient_quat hopen hcpt g
  have : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have hsum : ∀ x, quatHeckeOp g K f x =
      ∑ v : DecompQuotient K K g, f (x * ((v.out : D.QuatAdelic) * g)) := fun x ↦ by
    simp [quatHeckeOp, finsum_eq_sum_of_fintype, quatRightTranslate]
  refine ⟨?_, fun γ x ↦ ?_, fun u hu x ↦ quatHeckeOp_rightInv hopen hcpt g hf.2.2 u hu x⟩
  · simp_rw [show quatHeckeOp g K f = fun x ↦ ∑ v : DecompQuotient K K g,
      f (x * ((v.out : D.QuatAdelic) * g)) from funext hsum]
    exact isLocallyConstant_finset_sum _ _ fun v _ ↦ hf.1.comp_continuous (continuous_mul_const _)
  · simp only [hsum, map_sum, mul_assoc, hf.2.1 γ]

omit [IsTotallyReal F] in
private lemma evalAt_singleQuatUnit_self {D : QuatAlg F} (v : New.FinPlace F)
    (x : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v x) = x :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) v = _; simp)

omit [IsTotallyReal F] in
private lemma evalAt_singleQuatUnit_ne {D : QuatAlg F} {v w : New.FinPlace F} (h : w ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) w = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) w = 0; simp [New.singleAdele_of_ne h])

omit [IsTotallyReal F] in
private lemma quatAdelic_ext {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

omit [IsTotallyReal F] in
theorem quatHeckeT_comm (D : QuatAlg F) {v₁ v₂ : New.FinPlace F} (hne : v₁ ≠ v₂)
    (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (φ₂ : D.atFinPlace v₂ ≃ₐ[New.LocField v₂] Matrix (Fin 2) (Fin 2) (New.LocField v₂))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hp₁ : IsLocalProductAt D K v₁) (hp₂ : IsLocalProductAt D K v₂)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ u ∈ K, ∀ g, f (g * u) = f g) :
    quatHeckeT D v₁ φ₁ K (quatHeckeT D v₂ φ₂ K f) =
      quatHeckeT D v₂ φ₂ K (quatHeckeT D v₁ φ₁ K f) := by
  let x₁ := Units.map φ₁.symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v₁, 1])
  let x₂ := Units.map φ₂.symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v₂, 1])
  have : Finite (DecompQuotient K K (D.singleQuatUnit v₁ x₁)) := finite_decompQuotient_quat hopen hcpt _
  have : Finite (DecompQuotient K K (D.singleQuatUnit v₂ x₂)) := finite_decompQuotient_quat hopen hcpt _
  have : Fintype (DecompQuotient K K (D.singleQuatUnit v₁ x₁)) := Fintype.ofFinite _
  have : Fintype (DecompQuotient K K (D.singleQuatUnit v₂ x₂)) := Fintype.ofFinite _
  have hrep {v : New.FinPlace F} (hp : IsLocalProductAt D K v) (x₀ : (D.atFinPlace v)ˣ)
      (q : DecompQuotient K K (D.singleQuatUnit v x₀)) {h : D.QuatAdelic → V}
      (hh : ∀ u ∈ K, ∀ x, h (x * u) = h x) (x : D.QuatAdelic) :
      h (x * ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀)) =
        h (x * (D.singleQuatUnit v (D.evalAt v q.out * x₀))) := by
    let r := D.singleQuatUnit v (D.evalAt v q.out)
    have hcomm : D.singleQuatUnit v x₀ * (r⁻¹ * (q.out : D.QuatAdelic)) =
        (r⁻¹ * (q.out : D.QuatAdelic)) * D.singleQuatUnit v x₀ := quatAdelic_ext fun w ↦ by
      simp only [map_mul, map_inv]
      by_cases hw : w = v
      · subst hw; simp [r, evalAt_singleQuatUnit_self]
      · simp [r, evalAt_singleQuatUnit_ne hw]
    have heq : (D.singleQuatUnit v (D.evalAt v q.out * x₀))⁻¹ *
        ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀) = r⁻¹ * (q.out : D.QuatAdelic) := by
      rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (D.singleQuatUnit v (D.evalAt v q.out))⁻¹ _, ← hcomm]; group
    rw [show x * ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀) =
        (x * D.singleQuatUnit v (D.evalAt v q.out * x₀)) *
          ((D.singleQuatUnit v (D.evalAt v q.out * x₀))⁻¹ * ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀)) by group]
    exact hh _ (heq ▸ K.mul_mem (K.inv_mem (hp q.out q.out.2)) q.out.2) _
  have hcomm (a : (D.atFinPlace v₁)ˣ) (b : (D.atFinPlace v₂)ˣ) :
      D.singleQuatUnit v₁ a * D.singleQuatUnit v₂ b = D.singleQuatUnit v₂ b * D.singleQuatUnit v₁ a :=
    quatAdelic_ext fun w ↦ by
      simp only [map_mul]
      by_cases h1 : w = v₁
      · subst h1; simp [evalAt_singleQuatUnit_self, evalAt_singleQuatUnit_ne hne]
      · by_cases h2 : w = v₂
        · subst h2; simp [evalAt_singleQuatUnit_self, evalAt_singleQuatUnit_ne hne.symm]
        · simp [evalAt_singleQuatUnit_ne h1, evalAt_singleQuatUnit_ne h2]
  have hstep {v w : New.FinPlace F} (hp : IsLocalProductAt D K v) (x₀ : (D.atFinPlace v)ˣ)
      (hp' : IsLocalProductAt D K w) (y₀ : (D.atFinPlace w)ˣ)
      [Fintype (DecompQuotient K K (D.singleQuatUnit v x₀))]
      [Fintype (DecompQuotient K K (D.singleQuatUnit w y₀))] (x : D.QuatAdelic) :
      (∑ q : DecompQuotient K K (D.singleQuatUnit v x₀),
          ∑ p : DecompQuotient K K (D.singleQuatUnit w y₀),
            f (x * ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀) * ((p.out : D.QuatAdelic) * D.singleQuatUnit w y₀))) =
        ∑ q : DecompQuotient K K (D.singleQuatUnit v x₀), ∑ p : DecompQuotient K K (D.singleQuatUnit w y₀),
          f (x * D.singleQuatUnit v (D.evalAt v q.out * x₀) * D.singleQuatUnit w (D.evalAt w p.out * y₀)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (∑ p : DecompQuotient K K (D.singleQuatUnit w y₀),
        f (x * ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀) * ((p.out : D.QuatAdelic) * D.singleQuatUnit w y₀))) =
        quatHeckeOp (D.singleQuatUnit w y₀) K f (x * ((q.out : D.QuatAdelic) * D.singleQuatUnit v x₀)) by
          simp [quatHeckeOp, finsum_eq_sum_of_fintype, quatRightTranslate],
      hrep hp x₀ q (quatHeckeOp_rightInv hopen hcpt (D.singleQuatUnit w y₀) hf) x]
    simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
      quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun p _ ↦ hrep hp' y₀ p hf _
  ext x; dsimp only [quatHeckeT, QuatAlg.diagAtPlace]
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hstep hp₁ x₁ hp₂ x₂ x, hstep hp₂ x₂ hp₁ x₁ x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by simp only [mul_assoc, hcomm]

omit [IsTotallyReal F] in
theorem quatConvOp_mem_definiteQuatForms (D : QuatAlg F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {f : DefiniteQuatFn D w} (hf : f ∈ DefiniteQuatForms D w K) :
    quatConvOp D w K φ f ∈ DefiniteQuatForms D w K := by
  have hfin (g : D.QuatAdelic) :
      quatConvOp D w K φ f g = ∑ q ∈ hφ.2.2.toFinset, φ q.out • f (g * q.out) :=
    tsum_eq_sum fun q hq ↦ by simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
  refine ⟨?_, fun γ g ↦ ?_, fun u hu g ↦ ?_⟩
  · simp_rw [show quatConvOp D w K φ f = fun g ↦ ∑ q ∈ hφ.2.2.toFinset, φ q.out • f (g * q.out) from funext hfin]
    exact isLocallyConstant_finset_sum _ _ fun q _ ↦ (hf.1.comp_continuous (continuous_mul_const _)).comp (φ q.out • ·)
  · simp only [hfin, map_sum, map_smul, mul_assoc]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hf.2.1 γ]
  · simp only [quatConvOp]
    refine (tsum_congr fun q : D.QuatAdelic ⧸ K ↦ ?_).trans
      (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K)) (fun q : D.QuatAdelic ⧸ K ↦ φ q.out • f (g * q.out)))
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (u * q.out)
    have hmk : (QuotientGroup.mk (s := K) (u * q.out) : D.QuatAdelic ⧸ K) = (⟨u, hu⟩ : K) • q := by
      change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := K) q.out : D.QuatAdelic ⧸ K) = _
      rw [QuotientGroup.out_eq']
    have hout : ((MulAction.toPerm (⟨u, hu⟩ : K) q).out : D.QuatAdelic) = u * q.out * k := by
      simpa [MulAction.toPerm_apply, hmk] using hk
    rw [hout, hφ.2.1 k k.2, hφ.1 u hu, show g * (u * q.out * k) = (g * u * q.out) * k by group, hf.2.2 k k.2]

end Lib.HilbertGalois
