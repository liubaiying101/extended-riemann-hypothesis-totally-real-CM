module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Total Fraction Ring `K = TotalFrac G` and Product Representation `ρProd` (DK §9.2)

Defines the total fraction ring `TotalFrac G ≃ ∏_{f ∈ Mbar} FractionRing O'` (Dasgupta–Kakde
(2023), eq. (112)), its eigensystem embeddings `R_Ψ → 𝕋_𝔐 → 𝕋̃_𝔐 ↪ K`, the glued Galois
representation `ρProd : Gal(New.Ω/F) →* GL₂(K)`, the characters `psiGal` and `epsPow`, and
`ρProd_unramified`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section TotalFracDefs

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m} [Algebra F New.Ω]

/-- The total fraction ring `K = ∏_{f ∈ Mbar} FractionRing O'` of DK (112) (`dk.txt L3685–3687`),
wrapped as a structure to prevent `Pi.algebra` typeclass diamonds with the eigensystem embeddings
`R_Ψ → 𝕋_𝔐 → 𝕋̃_𝔐 ↪ K`. -/
@[ext]
structure TotalFrac (G : OrdinaryHilbertGaloisRepDatum E) : Type where
  val : G.Mbar → FractionRing G.O'

namespace TotalFrac

variable {G : OrdinaryHilbertGaloisRepDatum E}

instance : Zero (TotalFrac G) := ⟨⟨0⟩⟩
instance : One (TotalFrac G) := ⟨⟨1⟩⟩
instance : Add (TotalFrac G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (TotalFrac G) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (TotalFrac G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : Mul (TotalFrac G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
instance : SMul ℕ (TotalFrac G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (TotalFrac G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : Pow (TotalFrac G) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
instance : NatCast (TotalFrac G) := ⟨fun n ↦ ⟨n⟩⟩
instance : IntCast (TotalFrac G) := ⟨fun n ↦ ⟨n⟩⟩

instance : CommRing (TotalFrac G) :=
  Function.Injective.commRing TotalFrac.val (fun _ _ h ↦ TotalFrac.ext h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] lemma val_add (x y : TotalFrac G) (f : G.Mbar) : (x + y).val f = x.val f + y.val f := rfl
@[simp] lemma val_sub (x y : TotalFrac G) (f : G.Mbar) : (x - y).val f = x.val f - y.val f := rfl
@[simp] lemma val_neg (x : TotalFrac G) (f : G.Mbar) : (-x).val f = -x.val f := rfl
@[simp] lemma val_mul (x y : TotalFrac G) (f : G.Mbar) : (x * y).val f = x.val f * y.val f := rfl
@[simp] lemma val_zero (f : G.Mbar) : (0 : TotalFrac G).val f = 0 := rfl
@[simp] lemma val_one (f : G.Mbar) : (1 : TotalFrac G).val f = 1 := rfl
@[simp] lemma val_natCast (n : ℕ) (f : G.Mbar) : (n : TotalFrac G).val f = (n : FractionRing G.O') := rfl
@[simp] lemma val_pow (x : TotalFrac G) (n : ℕ) (f : G.Mbar) : (x ^ n).val f = x.val f ^ n := rfl

/-- Projection `TotalFrac G →+* FractionRing G.O'` onto the `f`-th factor. -/
def evalHom (f : G.Mbar) : TotalFrac G →+* FractionRing G.O' where
  toFun x := x.val f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An element of `TotalFrac G` is a unit iff every coordinate in `FractionRing G.O'` is nonzero. -/
theorem isUnit_iff (x : TotalFrac G) : IsUnit x ↔ ∀ f : G.Mbar, x.val f ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ f h0
    have h1 : (u : TotalFrac G).val f * (↑u⁻¹ : TotalFrac G).val f = 1 :=
      congrArg (fun z : TotalFrac G ↦ z.val f) u.mul_inv
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hx
    refine ⟨⟨x, ⟨fun f ↦ (x.val f)⁻¹⟩, ?_, ?_⟩, rfl⟩
    · ext f; exact mul_inv_cancel₀ (hx f)
    · ext f; exact inv_mul_cancel₀ (hx f)

/-- Eigensystem embedding `𝕋̃_𝔐 →+* TotalFrac G`. -/
def ofTtildeHom (G : OrdinaryHilbertGaloisRepDatum E) : E.Ttilde →+* TotalFrac G where
  toFun t := ⟨fun f ↦ algebraMap G.O' (FractionRing G.O') (G.eig f t)⟩
  map_one' := by ext f; simp
  map_mul' a b := by ext f; simp
  map_zero' := by ext f; simp
  map_add' a b := by ext f; simp

instance instAlgebraTtilde : Algebra E.Ttilde (TotalFrac G) :=
  (ofTtildeHom G).toAlgebra

/-- Eigensystem embedding `𝕋_𝔐 →+* TotalFrac G`. -/
def ofTsubHom (G : OrdinaryHilbertGaloisRepDatum E) : E.Tsub →+* TotalFrac G :=
  (ofTtildeHom G).comp E.Tsub.val.toRingHom

instance instAlgebraRΨ :
    Algebra (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G) :=
  ((ofTtildeHom G).comp (algebraMap _ E.Ttilde)).toAlgebra

/-- Canonical ring homomorphism `ℤ_[ℓ] →+* TotalFrac G` factoring through `O → 𝕋̃_𝔐 → K`. -/
def ofPadicIntHom (G : OrdinaryHilbertGaloisRepDatum E) : ℤ_[ℓ] →+* TotalFrac G :=
  (ofTtildeHom G).comp ((algebraMap O E.Ttilde).comp (algebraMap ℤ_[ℓ] O))

instance : IsScalarTower (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Ttilde (TotalFrac G) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub (TotalFrac G) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- `𝕋̃_𝔐 → TotalFrac G` is injective (from `G.eig_injective` and `IsFractionRing.injective`). -/
theorem algebraMap_Ttilde_injective (G : OrdinaryHilbertGaloisRepDatum E) :
    Function.Injective (algebraMap E.Ttilde (TotalFrac G)) := by
  intro a b hab
  apply G.eig_injective
  funext f
  have hf := congrArg (fun z : TotalFrac G ↦ z.val f) hab
  exact IsFractionRing.injective G.O' (FractionRing G.O') hf

/-- `𝕋_𝔐 → TotalFrac G` is injective. -/
theorem ofTsubHom_injective (G : OrdinaryHilbertGaloisRepDatum E) :
    Function.Injective (ofTsubHom G) :=
  (algebraMap_Ttilde_injective G).comp Subtype.val_injective

/-- Componentwise matrix extraction `M ↦ M.map (evalHom f)` on `GL₂(TotalFrac G)`. -/
def evalGL (f : G.Mbar) : GL (Fin 2) (TotalFrac G) →* GL (Fin 2) (FractionRing G.O') :=
  Matrix.GeneralLinearGroup.map (evalHom f)

/-- Assemble a family of matrices in `GL₂(FractionRing G.O')` into `GL₂(TotalFrac G)`. -/
def mkGL (M : G.Mbar → GL (Fin 2) (FractionRing G.O')) : GL (Fin 2) (TotalFrac G) where
  val := Matrix.of fun i j ↦ ⟨fun f ↦ (M f : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j⟩
  inv := Matrix.of fun i j ↦ ⟨fun f ↦ ((M f)⁻¹ : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j⟩
  val_inv := by
    ext i j f
    have h := congrFun (congrFun (M f).val_inv i) j
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij] using h
  inv_val := by
    ext i j f
    have h := congrFun (congrFun (M f).inv_val i) j
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij] using h

@[simp]
lemma evalGL_mkGL (M : G.Mbar → GL (Fin 2) (FractionRing G.O')) (f : G.Mbar) :
    evalGL f (mkGL M) = M f := by
  ext i j
  rfl

end TotalFrac

/-- The glued `2 × 2` Galois representation `ρ = ∏_{f ∈ Mbar} ρ_f : Gal(New.Ω/F) →* GL₂(K)` of
DK §9.2 (`dk.txt L3689–3692`). -/
def ρProd (G : OrdinaryHilbertGaloisRepDatum E) :
    Gal(New.Ω/F) →* GL (Fin 2) (TotalFrac G) where
  toFun σ := TotalFrac.mkGL fun f ↦
    Matrix.GeneralLinearGroup.map (algebraMap G.O' (FractionRing G.O')) (G.ρ f σ)
  map_one' := by
    ext i j f
    by_cases hij : i = j <;>
      simp [TotalFrac.mkGL, Matrix.one_apply, hij]
  map_mul' σ τ := by
    ext i j f
    change (repMatrixK (G.ρ f) (σ * τ)) i j =
      ((repMatrixK (G.ρ f) σ) * (repMatrixK (G.ρ f) τ)) i j
    simp [repMatrixK, map_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Galois character `ψ : Gal(New.Ω/F) →* R_Ψˣ` induced by restriction to `Gal(H/F)`. -/
def psiGal [Algebra H New.Ω] [IsScalarTower F H New.Ω] :
    Gal(New.Ω/F) →* (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)ˣ :=
  let gHom : (H ≃ₐ[F] H) →* (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)ˣ :=
    { toFun := fun g ↦
        { val := algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single g (1 : ℤ))
          inv := algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single g⁻¹ (1 : ℤ))
          val_inv := by
            rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
              ← MonoidAlgebra.one_def, map_one]
          inv_val := by
            rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
              ← MonoidAlgebra.one_def, map_one] }
      map_one' := Units.ext (by
        change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ)) = 1
        rw [← MonoidAlgebra.one_def, map_one])
      map_mul' := fun a b ↦ Units.ext (by
        change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single (a * b) (1 : ℤ)) =
          algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single a (1 : ℤ)) *
            algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single b (1 : ℤ))
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]) }
  gHom.comp (AlgEquiv.restrictNormalHom H)

/-- The power `ε_cyc^{k-1} : Gal(New.Ω/F) →* ℤ_[ℓ]ˣ` of the `ℓ`-adic cyclotomic character. -/
def epsPow (E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m) :
    Gal(New.Ω/F) →* ℤ_[ℓ]ˣ :=
  (powMonoidHom (E.k - 1)).comp (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ)

/-- `ρProd` is unramified outside `D.T` and primes dividing `ℓ` (DK §9.2 (1), `dk.txt L3699`). -/
theorem ρProd_unramified (G : OrdinaryHilbertGaloisRepDatum E)
    (v : HeightOneSpectrum (𝓞 F)) (hvT : v ∉ D.T) (hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (A : ValuationSubring New.Ω) (hA : New.IsPlaceOver A v)
    (g : Gal(New.Ω/F)) (hg : g ∈ New.inertiaGroup Gal(New.Ω/F) A) :
    ρProd G g = 1 := by
  ext i j f
  have h1 := G.unramified f v hvT hvℓ A hA g hg
  by_cases hij : i = j <;>
    simp [ρProd, TotalFrac.mkGL, h1, hij]

/-- For any submodule `S` of a finitely generated module `M` over a Noetherian ring `O` and any
scalar `a : O`, the `a`-power torsion in `M ⧸ S` has bounded exponent `N`. -/
theorem exists_pow_smul_mem_of_pow_smul_mem {O M : Type*} [CommRing O] [IsNoetherianRing O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] (S : Submodule O M) (a : O) :
    ∃ N : ℕ, ∀ (k : ℕ) (y : M), a ^ k • y ∈ S → a ^ N • y ∈ S := by
  let Q := M ⧸ S
  let T : Submodule O Q :=
    { carrier := {q : Q | ∃ n : ℕ, a ^ n • q = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {x y} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
        rw [smul_add, pow_add, mul_smul, mul_smul, hn, smul_zero, add_zero, smul_comm, hm, smul_zero]⟩
      smul_mem' := fun c {x} ⟨n, hn⟩ ↦ ⟨n, by rw [smul_comm, hn, smul_zero]⟩ }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
  have hmem : ∀ q ∈ s, ∃ n : ℕ, a ^ n • q = 0 := fun q hq ↦
    show q ∈ T from hs ▸ Submodule.subset_span (Finset.mem_coe.mpr hq)
  choose n hn using hmem
  refine ⟨s.attach.sup fun q ↦ n q.1 q.2, fun k y hy ↦ ?_⟩
  have hq : Submodule.Quotient.mk (p := S) y ∈ T := ⟨k, by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hy⟩
  rw [← hs] at hq
  have hkill : a ^ (s.attach.sup fun q ↦ n q.1 q.2) • Submodule.Quotient.mk (p := S) y = 0 := by
    refine Submodule.span_induction (p := fun q _ ↦ a ^ (s.attach.sup fun x ↦ n x.1 x.2) • q = 0)
      (fun q hq ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_comm, hx, smul_zero]) hq
    have hq' : q ∈ s := Finset.mem_coe.mp hq
    have hle : n q hq' ≤ s.attach.sup fun x ↦ n x.1 x.2 :=
      Finset.le_sup (f := fun x : {x // x ∈ s} ↦ n x.1 x.2) (Finset.mem_attach s ⟨q, hq'⟩)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hn q hq', smul_zero]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkill
  exact hkill

/-- The `O`-submodule of `G.Mbar → G.O'` given by the eigensystem image of `E.Tsub`. -/
def eigImageSubmodule (G : OrdinaryHilbertGaloisRepDatum E) : Submodule O (G.Mbar → G.O') where
  carrier := Set.range fun (t : E.Tsub) f ↦ G.eig f (t : E.Ttilde)
  zero_mem' := ⟨0, funext fun f ↦ by simp⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, funext fun f ↦ by simp [← ha, ← hb]⟩
  smul_mem' := fun c _ ⟨t, ht⟩ ↦
    ⟨algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub
        (algebraMap O _ c) * t,
      funext fun f ↦ by
        simp [← ht, Algebra.smul_def, ← IsScalarTower.algebraMap_apply O _ E.Ttilde]⟩

end TotalFracDefs

end Lib.BrumerStark.Ribet
