module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper10
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Subsingleton

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

def resBTrivialIso (R : Type) [CommRing R] :
    (RationalGL2.resB R).obj (RationalGL2.trivialGL2 R) ≅ RationalGL2.trivialB R := by
  dsimp only [RationalGL2.resB, TauCeti.ComoduleCat.corestrict, RationalGL2.trivialGL2,
    RationalGL2.trivialB]
  letI : TauCeti.Comodule R (RationalGL2.OGL2 R) R := TauCeti.Comodule.trivial
  letI : TauCeti.Comodule R (RationalGL2.OB R) R := TauCeti.Comodule.trivial
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (LinearEquiv.refl R R)
    (LinearMap.ext fun (r : R) ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply]
  change TauCeti.Comodule.corestrictCoact (M := R) (RationalGL2.gl2ToB R).hom.toCoalgHom r =
    r ⊗ₜ[R] (1 : RationalGL2.OB R)
  rw [TauCeti.Comodule.corestrictCoact_apply]
  change (TensorProduct.map (LinearMap.id : R →ₗ[R] R) (RationalGL2.gl2ToB R).hom.toLinearMap)
      (r ⊗ₜ[R] (1 : RationalGL2.OGL2 R)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg (r ⊗ₜ[R] ·) (map_one (RationalGL2.gl2ToB R).hom)

def adTensorPowAddIso (m n : ℕ) :
    RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (adTensorPow ℤ m))
        ((RationalGL2.resB ℤ).obj (adTensorPow ℤ n)) ≅
      (RationalGL2.resB ℤ).obj (adTensorPow ℤ (m + n)) := by
  induction m with
  | zero =>
    exact (tensorBMapIso ℤ (resBTrivialIso ℤ) (Iso.refl _)).trans
      ((tensorBComm ℤ (RationalGL2.trivialB ℤ) _).trans
        ((tensorBRid ℤ _).trans (eqToIso (congrArg (fun k ↦ (RationalGL2.resB ℤ).obj (adTensorPow ℤ k))
          (Nat.zero_add n).symm))))
  | succ m ih =>
    have hstep :
        RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (adTensorPow ℤ (m + 1)))
            ((RationalGL2.resB ℤ).obj (adTensorPow ℤ n)) ≅
          RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ))
            ((RationalGL2.resB ℤ).obj (adTensorPow ℤ (m + n))) :=
      (tensorBMapIso ℤ (resBTensorIso ℤ (RationalGL2.adObj ℤ) (adTensorPow ℤ m)) (Iso.refl _)).trans
        ((tensorBAssoc ℤ _ _ _).trans (tensorBMapIso ℤ (Iso.refl _) ih))
    exact hstep.trans ((resBTensorIso ℤ (RationalGL2.adObj ℤ) (adTensorPow ℤ (m + n))).symm.trans
      (eqToIso (congrArg (fun k ↦ (RationalGL2.resB ℤ).obj (adTensorPow ℤ k))
        (Nat.succ_add m n).symm)))

def piBModPUnitIso (R : Type) [CommRing R] (A : RationalGL2.BMod R) :
    piBMod R (fun _ : PUnit ↦ A) ≅ A where
  hom := piBProj R (fun _ : PUnit ↦ A) PUnit.unit
  inv := piBSingle R (fun _ : PUnit ↦ A) PUnit.unit
  hom_inv_id := by
    apply TauCeti.ComoduleCat.hom_ext
    intro v
    refine funext fun () ↦ ?_
    change (piBSingle R (fun _ : PUnit ↦ A) () ((piBProj R (fun _ : PUnit ↦ A) ()) v)) () = v ()
    rw [piBProj_apply, piBSingle_apply, Pi.single_eq_same]
  inv_hom_id := by
    apply TauCeti.ComoduleCat.hom_ext
    intro a
    change (piBProj R (fun _ : PUnit ↦ A) ()) ((piBSingle R (fun _ : PUnit ↦ A) ()) a) = a
    rw [piBProj_apply, piBSingle_apply, Pi.single_eq_same]

def piBModCongr (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : ι → RationalGL2.BMod R} (e : ∀ i, A i ≅ B i) :
    piBMod R A ≅ piBMod R B :=
  let f : piBMod R A ⟶ piBMod R B := piBLift R B (piBMod R A) (fun i ↦ piBProj R A i ≫ (e i).hom)
  let g : piBMod R B ⟶ piBMod R A := piBLift R A (piBMod R B) (fun i ↦ piBProj R B i ≫ (e i).inv)
  { hom := f
    inv := g
    hom_inv_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun i ↦ ?_
      change (g (f v)) i = v i
      dsimp only [g, f]
      rw [piBLift_apply]
      change (e i).inv (piBProj R B i (piBLift R B (piBMod R A) (fun j ↦ piBProj R A j ≫ (e j).hom) v)) = v i
      rw [piBProj_apply, piBLift_apply]
      change (e i).inv ((e i).hom (piBProj R A i v)) = v i
      rw [piBProj_apply]
      exact congrArg (fun h : A i ⟶ A i ↦ h (v i)) (e i).hom_inv_id
    inv_hom_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun i ↦ ?_
      change (f (g v)) i = v i
      dsimp only [f, g]
      rw [piBLift_apply]
      change (e i).hom (piBProj R A i (piBLift R A (piBMod R B) (fun j ↦ piBProj R B j ≫ (e j).inv) v)) = v i
      rw [piBProj_apply, piBLift_apply]
      change (e i).hom ((e i).inv (piBProj R B i v)) = v i
      rw [piBProj_apply]
      exact congrArg (fun h : B i ⟶ B i ↦ h (v i)) (e i).inv_hom_id }

def piBModReindexIso (R : Type) [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (B : ι → RationalGL2.BMod R) (e : κ ≃ ι) :
    piBMod R B ≅ piBMod R (B ∘ e) :=
  let f : piBMod R B ⟶ piBMod R (B ∘ e) :=
    piBLift R (B ∘ e) (piBMod R B) (fun k ↦ piBProj R B (e k))
  let g : piBMod R (B ∘ e) ⟶ piBMod R B :=
    piBLift R B (piBMod R (B ∘ e))
      (fun i ↦ piBProj R (B ∘ e) (e.symm i) ≫ eqToHom (congrArg B (e.apply_symm_apply i)))
  { hom := f
    inv := g
    hom_inv_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun i ↦ ?_
      change (g (f v)) i = v i
      dsimp only [g, f]
      rw [piBLift_apply]
      change eqToHom (congrArg B (e.apply_symm_apply i))
          (piBProj R (B ∘ e) (e.symm i) (piBLift R (B ∘ e) (piBMod R B) (fun k ↦ piBProj R B (e k)) v)) = v i
      rw [piBProj_apply, piBLift_apply, piBProj_apply]
      have he : ∀ {j : ι} (hj : j = i), eqToHom (congrArg B hj) (v j) = v i := fun hj ↦ by subst hj; rfl
      exact he (e.apply_symm_apply i)
    inv_hom_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun k ↦ ?_
      change (f (g v)) k = v k
      dsimp only [f, g]
      rw [piBLift_apply]
      change piBProj R B (e k) (piBLift R B (piBMod R (B ∘ e)) _ v) = v k
      rw [piBProj_apply, piBLift_apply]
      change eqToHom (congrArg B (e.apply_symm_apply (e k))) (piBProj R (B ∘ e) (e.symm (e k)) v) = v k
      rw [piBProj_apply]
      have hs : e.symm (e k) = k := e.symm_apply_apply k
      have heq : ∀ {j : κ} (hj : j = k),
          eqToHom (congrArg B (congrArg e hj)) (v j) = v k := fun hj ↦ by subst hj; rfl
      have he2 : e.apply_symm_apply (e k) = congrArg e hs := by subsingleton
      rw [he2]
      exact heq hs }

def piBModSigmaIso (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (B : ∀ i, κ i → RationalGL2.BMod R) :
    piBMod R (fun i ↦ piBMod R (B i)) ≅ piBMod R (fun p : Σ i, κ i ↦ B p.1 p.2) :=
  let f : piBMod R (fun i ↦ piBMod R (B i)) ⟶ piBMod R (fun p : Σ i, κ i ↦ B p.1 p.2) :=
    piBLift R (fun p : Σ i, κ i ↦ B p.1 p.2) (piBMod R (fun i ↦ piBMod R (B i)))
      (fun p ↦ piBProj R (fun i ↦ piBMod R (B i)) p.1 ≫ piBProj R (B p.1) p.2)
  let g : piBMod R (fun p : Σ i, κ i ↦ B p.1 p.2) ⟶ piBMod R (fun i ↦ piBMod R (B i)) :=
    piBLift R (fun i ↦ piBMod R (B i)) (piBMod R (fun p : Σ i, κ i ↦ B p.1 p.2))
      (fun i ↦ piBLift R (B i) (piBMod R (fun p : Σ i, κ i ↦ B p.1 p.2))
        (fun k ↦ piBProj R (fun p : Σ i, κ i ↦ B p.1 p.2) (⟨i, k⟩ : Σ i, κ i)))
  { hom := f
    inv := g
    hom_inv_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun i ↦ funext fun k ↦ ?_
      change ((g (f v)) i) k = v i k
      dsimp only [g, f]
      rw [piBLift_apply, piBLift_apply, piBProj_apply, piBLift_apply]
      change piBProj R (B i) k (piBProj R (fun i' ↦ piBMod R (B i')) i v) = v i k
      rw [piBProj_apply, piBProj_apply]
    inv_hom_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun p ↦ ?_
      rcases p with ⟨i, k⟩
      change (f (g v)) ⟨i, k⟩ = v ⟨i, k⟩
      dsimp only [f, g]
      rw [piBLift_apply]
      change piBProj R (B i) k (piBProj R (fun i' ↦ piBMod R (B i')) i (g v)) = v ⟨i, k⟩
      rw [piBProj_apply, piBProj_apply]
      dsimp only [g]
      rw [piBLift_apply, piBLift_apply, piBProj_apply] }

def HasAdPiBase (sh : MatrixShape) (P : RPolyBChain sh) : Prop :=
  ∀ q : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (B : ι → RationalGL2.BMod ℤ),
    Nonempty (P.base q ≅ piBMod ℤ B) ∧
      ∀ i : ι, ∃ m : ℕ, Nonempty (B i ≅ (RationalGL2.resB ℤ).obj (adTensorPow ℤ m))

lemma hasAdPiBase_unit (sh : MatrixShape) : HasAdPiBase sh (unitRPolyBChain sh) := by
  intro q
  cases q with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, fun _ ↦ (RationalGL2.resB ℤ).obj (adTensorPow ℤ 0),
      ⟨?_⟩, fun _ ↦ ⟨0, ⟨Iso.refl _⟩⟩⟩
    exact (resBTrivialIso ℤ).symm.trans (piBModPUnitIso ℤ _).symm
  | succ q =>
    refine ⟨Fin 0, inferInstance, inferInstance, fun i ↦ Fin.elim0 i,
      ⟨Iso.refl _⟩, fun i ↦ Fin.elim0 i⟩

lemma hasAdPiBase_tensor {sh : MatrixShape} {P Q : RPolyBChain sh}
    (hP : HasAdPiBase sh P) (hQ : HasAdPiBase sh Q) :
    HasAdPiBase sh (tensorRPolyBChain P Q) := by
  intro n
  choose ιP _ _ BP hBPiso hBPad using hP
  choose ιQ _ _ BQ hBQiso hBQad using hQ
  let ι := Σ p : Fin (n + 1), ιP p.1 × ιQ (n - p.1)
  let B : ι → RationalGL2.BMod ℤ := fun ⟨p, i, j⟩ ↦
    RationalGL2.tensorB ℤ (BP p.1 i) (BQ (n - p.1) j)
  refine ⟨ι, inferInstance, inferInstance, B, ⟨?_⟩, fun ⟨p, i, j⟩ ↦ ?_⟩
  · have hstep : ∀ p : Fin (n + 1),
        RationalGL2.tensorB ℤ (P.base p.1) (Q.base (n - p.1)) ≅
          piBMod ℤ (fun q : ιP p.1 × ιQ (n - p.1) ↦
            RationalGL2.tensorB ℤ (BP p.1 q.1) (BQ (n - p.1) q.2)) := fun p ↦ by
      let eP := Classical.choice (hBPiso p.1)
      let eQ := Classical.choice (hBQiso (n - p.1))
      have h1 := tensorBMapIso ℤ eP eQ
      have h2 := tensorBPiRightIso ℤ (piBMod ℤ (BP p.1)) (BQ (n - p.1))
      have h3 := piBModCongr ℤ fun j ↦
        (tensorBComm ℤ (piBMod ℤ (BP p.1)) (BQ (n - p.1) j)).trans
          (tensorBPiRightIso ℤ (BQ (n - p.1) j) (BP p.1))
      have h4 := piBModSigmaIso ℤ (fun j (i : ιP p.1) ↦
        RationalGL2.tensorB ℤ (BQ (n - p.1) j) (BP p.1 i))
      have h5 := piBModReindexIso ℤ
        (fun q : ιQ (n - p.1) × ιP p.1 ↦ RationalGL2.tensorB ℤ (BQ (n - p.1) q.1) (BP p.1 q.2))
        (Equiv.sigmaEquivProd (ιQ (n - p.1)) (ιP p.1))
      have h6 := piBModReindexIso ℤ
        (fun q : ιP p.1 × ιQ (n - p.1) ↦ RationalGL2.tensorB ℤ (BQ (n - p.1) q.2) (BP p.1 q.1))
        (Equiv.prodComm (ιQ (n - p.1)) (ιP p.1))
      have h7 := piBModCongr ℤ fun q : ιP p.1 × ιQ (n - p.1) ↦
        tensorBComm ℤ (BQ (n - p.1) q.2) (BP p.1 q.1)
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.symm.trans (h6.symm.trans h7)))))
    exact (piBModCongr ℤ hstep).trans (piBModSigmaIso ℤ _)
  · obtain ⟨m₁, ⟨e₁⟩⟩ := hBPad p.1 i
    obtain ⟨m₂, ⟨e₂⟩⟩ := hBQad (n - p.1) j
    exact ⟨m₁ + m₂, ⟨(tensorBMapIso ℤ e₁ e₂).trans (adTensorPowAddIso m₁ m₂)⟩⟩

lemma borelCohomology_hasAdPiBase_subsingleton {sh : MatrixShape} {P : RPolyBChain sh}
    (hP : HasAdPiBase sh P) (q : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (RationalGL2.borelCohomology ℤ ((toBChainComplex P).X q) k) := by
  obtain ⟨ι, _, _, B, ⟨e⟩, hBad⟩ := hP q
  exact borelCohomology_subsingleton_of_iso (tensorBMapIso ℤ (Iso.refl _) e)
    (borelCohomology_tensorRPoly_pi_subsingleton sh B hBad hk)


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
