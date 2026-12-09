module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelPoints
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Product Decomposition of `dpLocalModel`

Constructs the canonical `R`-linear equivalence
`dpProdEquiv : ((A₁ × A₂) × Dual R (A₁ × A₂)) ≃ₗ[R] (A₁ × Dual R A₁) × (A₂ × Dual R A₂)`,
proves the isotropic rank lower bound `finrank_le_rankAtStalk_of_isotropic`, and deduces the
product decomposition `exists_iso_dpLocalModel_prod`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- Canonical `R`-linear equivalence decomposing `(A₁ × A₂) × Dual R (A₁ × A₂)` into
`(A₁ × Dual R A₁) × (A₂ × Dual R A₂)`. -/
def dpProdEquiv (R A₁ A₂ : Type u) [CommRing R] [CommRing A₁] [CommRing A₂]
    [Algebra R A₁] [Algebra R A₂] :
    ((A₁ × A₂) × Module.Dual R (A₁ × A₂)) ≃ₗ[R]
      (A₁ × Module.Dual R A₁) × (A₂ × Module.Dual R A₂) where
  toFun p := ((p.1.1, p.2.comp (LinearMap.inl R A₁ A₂)), (p.1.2, p.2.comp (LinearMap.inr R A₁ A₂)))
  invFun q := ((q.1.1, q.2.1), q.1.2.coprod q.2.2)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma canonicalSymplecticForm_baseChange_dpBaseChangeEquiv
    {R R' A : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (x y : (R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A)) :
    ((canonicalSymplecticForm R A).baseChange R')
        (dpBaseChangeEquiv R R' A x) (dpBaseChangeEquiv R R' A y) =
      canonicalSymplecticForm R' (R' ⊗[R] A) x y := by
  let e := dpBaseChangeEquiv R R' A
  have hB : (canonicalSymplecticForm R A).baseChange R' =
      (canonicalSymplecticForm R' (R' ⊗[R] A)).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap := by
    refine (TensorProduct.isBaseChange R _ R').algHom_ext _ _ fun ⟨a₁, f₁⟩ ↦
      (TensorProduct.isBaseChange R _ R').algHom_ext _ _ fun ⟨a₂, f₂⟩ ↦ ?_
    have he (a : A) (f : Module.Dual R A) : e.symm ((1 : R') ⊗ₜ[R] (a, f)) =
        (TensorProduct.mk R R' A 1 a,
          (TensorProduct.isBaseChange R A R').toDualBaseChange (1 ⊗ₜ[R] f)) := by
      simp [e, dpBaseChangeEquiv, TensorProduct.prodRight_tmul]
    change ((canonicalSymplecticForm R A).baseChange R') ((1 : R') ⊗ₜ[R] _) ((1 : R') ⊗ₜ[R] _) =
      (canonicalSymplecticForm R' (R' ⊗[R] A)) (e.symm ((1 : R') ⊗ₜ[R] _))
        (e.symm ((1 : R') ⊗ₜ[R] _))
    simp only [LinearMap.BilinForm.baseChange_tmul, one_mul, he, canonicalSymplecticForm,
      LinearMap.mk₂_apply, IsBaseChange.toDualBaseChange_tmul]
    rw [← map_sub, Algebra.algebraMap_eq_smul_one]
  simpa using LinearMap.congr_fun₂ hB (e x) (e y)

private lemma nondegenerate_canonicalSymplecticForm_baseChange
    (R A K : Type u) [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Module.Free R A] [Field K] [Algebra R K] :
    ((canonicalSymplecticForm R A).baseChange K).Nondegenerate := by
  have hl0 : (canonicalSymplecticForm K (K ⊗[R] A)).SeparatingLeft := fun ⟨x, f⟩ h ↦ by
    have hf : f = 0 := LinearMap.ext fun v ↦ by simpa [canonicalSymplecticForm] using h (v, 0)
    have hx : x = 0 := (Module.forall_dual_apply_eq_zero_iff K x).mp fun g ↦ by
      simpa [canonicalSymplecticForm] using h (0, g)
    ext <;> simp [hx, hf]
  have hnd : (canonicalSymplecticForm K (K ⊗[R] A)).Nondegenerate :=
    ⟨hl0, fun y hy ↦ hl0 y fun x ↦ by
      have h := hy x; simp only [canonicalSymplecticForm, LinearMap.mk₂_apply, sub_eq_zero] at h ⊢
      exact h.symm⟩
  let e := dpBaseChangeEquiv R K A
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;> rw [← e.apply_symm_apply u]
  · rw [hnd.1 (e.symm u) fun v ↦ by
      rw [← canonicalSymplecticForm_baseChange_dpBaseChangeEquiv, e.apply_symm_apply]
      exact hu (e v), map_zero]
  · rw [hnd.2 (e.symm u) fun v ↦ by
      rw [← canonicalSymplecticForm_baseChange_dpBaseChangeEquiv, e.apply_symm_apply]
      exact hu (e v), map_zero]

private lemma finrank_le_finrank_tensor_of_isotropic
    {R A B K : Type u} [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Module.Free R A] [CommRing B] [Algebra R B] [Field K] [Algebra B K] [Algebra R K]
    [IsScalarTower R B K] (N : Submodule B (B ⊗[R] (A × Module.Dual R A)))
    (hiso : N ≤ ((canonicalSymplecticForm R A).baseChange B).orthogonal N) :
    Module.finrank R A ≤ Module.finrank K (K ⊗[B] ((B ⊗[R] (A × Module.Dual R A)) ⧸ N)) := by
  let ω := (canonicalSymplecticForm R A).baseChange K
  let f := (IsScalarTower.toAlgHom R B K).toLinearMap.rTensor (A × Module.Dual R A)
  let Nκ := LinearMap.ker (Module.Grassmannian.baseChangeMkQ K N)
  have hNκ_iso : Nκ ≤ ω.orthogonal Nκ := by
    rw [show Nκ = Submodule.span K (f '' N) from Module.Grassmannian.ker_baseChangeMkQ N,
      Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z hz ↦
      (Submodule.span_le (p := (ω.flip (f x)).ker)).mpr ?_ hz
    rintro _ ⟨y, hy', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ω, f, LinearMap.BilinForm.flip_apply,
      LinearMap.BilinForm.baseChange_rTensor_rTensor]
    rw [(LinearMap.BilinForm.mem_orthogonal_iff.mp (hiso hx)) y hy', map_zero]
  let ι : Nκ →ₗ[K] Module.Dual K ((K ⊗[R] (A × Module.Dual R A)) ⧸ Nκ) :=
    { toFun := fun x ↦ Submodule.liftQ Nκ (ω.flip x.1) fun y hy ↦
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (hNκ_iso x.2)) y hy
      map_add' := fun _ _ ↦ LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun _ ↦ by
        change ω _ _ = ω _ _ + ω _ _; simp
      map_smul' := fun c _ ↦ LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun _ ↦ by
        change ω _ _ = c • ω _ _; simp }
  have hle1 := LinearMap.finrank_le_finrank_of_injective (f := ι) fun x y h ↦ Subtype.ext <|
    sub_eq_zero.mp <| (nondegenerate_canonicalSymplecticForm_baseChange R A K).2
      (x.1 - y.1) fun z ↦ by
        have hz := LinearMap.congr_fun h (Nκ.mkQ z)
        change ω z x.1 = ω z y.1 at hz; simpa [ω, sub_eq_zero] using hz
  rw [Subspace.dual_finrank_eq, (Module.Grassmannian.baseChangeMkQEquiv N).finrank_eq] at hle1
  have hsum := Nκ.finrank_quotient_add_finrank
  rw [(Module.Grassmannian.baseChangeMkQEquiv N).finrank_eq] at hsum
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R K)
  have hdim : Module.finrank K (K ⊗[R] (A × Module.Dual R A)) = 2 * Module.finrank R A := by
    rw [(dpBaseChangeEquiv R K A).symm.finrank_eq, Module.finrank_prod,
      Subspace.dual_finrank_eq, Module.finrank_baseChange]; ring
  omega

/-- For a finite free `R`-algebra `A` of rank `g`, any isotropic `B`-submodule `N` of
`B ⊗[R] (A × Dual R A)` with finite projective quotient has quotient rank at least `g` at every
prime ideal of `B`. -/
theorem finrank_le_rankAtStalk_of_isotropic {R A B : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Free R A] [CommRing B] [Algebra R B]
    (N : Submodule B (B ⊗[R] (A × Module.Dual R A)))
    [Module.Finite B ((B ⊗[R] (A × Module.Dual R A)) ⧸ N)]
    [Module.Projective B ((B ⊗[R] (A × Module.Dual R A)) ⧸ N)]
    (hiso : N ≤ ((canonicalSymplecticForm R A).baseChange B).orthogonal N)
    (p : PrimeSpectrum B) :
    Module.finrank R A ≤ Module.rankAtStalk ((B ⊗[R] (A × Module.Dual R A)) ⧸ N) p := by
  let _ : Algebra R p.asIdeal.ResidueField :=
    ((algebraMap B p.asIdeal.ResidueField).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B p.asIdeal.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  rw [Module.rankAtStalk_eq (R := B) p]; exact finrank_le_finrank_tensor_of_isotropic N hiso

private def dpProdBaseChangeEquiv (R A₁ A₂ B : Type u) [CommRing R] [CommRing A₁] [CommRing A₂]
    [Algebra R A₁] [Algebra R A₂] [CommRing B] [Algebra R B] :
    (B ⊗[R] ((A₁ × A₂) × Module.Dual R (A₁ × A₂))) ≃ₗ[B]
      (B ⊗[R] (A₁ × Module.Dual R A₁)) × (B ⊗[R] (A₂ × Module.Dual R A₂)) :=
  ((dpProdEquiv R A₁ A₂).baseChange R B _ _).trans (TensorProduct.prodRight R B B _ _)

private lemma canonicalSymplecticForm_dpProdBaseChangeEquiv
    {R A₁ A₂ B : Type u} [CommRing R] [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
    [CommRing B] [Algebra R B] (x y : B ⊗[R] ((A₁ × A₂) × Module.Dual R (A₁ × A₂))) :
    (((canonicalSymplecticForm R A₁).baseChange B).prod
        ((canonicalSymplecticForm R A₂).baseChange B))
        (dpProdBaseChangeEquiv R A₁ A₂ B x) (dpProdBaseChangeEquiv R A₁ A₂ B y) =
      (canonicalSymplecticForm R (A₁ × A₂)).baseChange B x y := by
  let e := dpProdBaseChangeEquiv R A₁ A₂ B
  have hB : (((canonicalSymplecticForm R A₁).baseChange B).prod
      ((canonicalSymplecticForm R A₂).baseChange B)).compl₁₂ e.toLinearMap e.toLinearMap =
      (canonicalSymplecticForm R (A₁ × A₂)).baseChange B := by
    refine (TensorProduct.isBaseChange R _ B).algHom_ext _ _ fun ⟨⟨a₁, a₂⟩, f⟩ ↦
      (TensorProduct.isBaseChange R _ B).algHom_ext _ _ fun ⟨⟨b₁, b₂⟩, g⟩ ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, e, dpProdBaseChangeEquiv,
      LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, TensorProduct.prodRight_tmul,
      LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.baseChange_tmul, TensorProduct.mk_apply,
      one_mul, canonicalSymplecticForm, LinearMap.mk₂_apply, dpProdEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk]
    rw [← add_smul]; refine congrArg (· • (1 : B)) ?_
    change (g (a₁, 0) - f (b₁, 0)) + (g (0, a₂) - f (0, b₂)) = g (a₁, a₂) - f (b₁, b₂)
    rw [show g (a₁, a₂) = g (a₁, 0) + g (0, a₂) by rw [← map_add]; simp,
      show f (b₁, b₂) = f (b₁, 0) + f (0, b₂) by rw [← map_add]; simp]; ring
  simpa using LinearMap.congr_fun₂ hB x y

private lemma algActionEnd_dpProdBaseChangeEquiv
    {R A₁ A₂ B : Type u} [CommRing R] [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
    [CommRing B] [Algebra R B] (a : A₁ × A₂) (x : B ⊗[R] ((A₁ × A₂) × Module.Dual R (A₁ × A₂))) :
    dpProdBaseChangeEquiv R A₁ A₂ B (((algActionEnd R (A₁ × A₂) a).baseChange B) x) =
      (((algActionEnd R A₁ a.1).baseChange B).prodMap ((algActionEnd R A₂ a.2).baseChange B))
        (dpProdBaseChangeEquiv R A₁ A₂ B x) := by
  let L₁ := (dpProdBaseChangeEquiv R A₁ A₂ B).toLinearMap ∘ₗ
    ((algActionEnd R (A₁ × A₂) a).baseChange B)
  let L₂ := (((algActionEnd R A₁ a.1).baseChange B).prodMap
    ((algActionEnd R A₂ a.2).baseChange B)) ∘ₗ (dpProdBaseChangeEquiv R A₁ A₂ B).toLinearMap
  have hL : L₁ = L₂ := by
    refine (TensorProduct.isBaseChange R _ B).algHom_ext _ _ fun ⟨⟨x₁, x₂⟩, f⟩ ↦ ?_
    simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe, dpProdBaseChangeEquiv,
      LinearEquiv.trans_apply, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      TensorProduct.prodRight_tmul, TensorProduct.mk_apply, LinearMap.prodMap_apply,
      algActionEnd, dpProdEquiv, LinearMap.coe_mk, LinearEquiv.coe_mk]
    congr 1 <;> refine congrArg ((1 : B) ⊗ₜ[R] ·) (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
    · exact congrArg f (Prod.ext rfl (mul_zero a.2))
    · exact congrArg f (Prod.ext (mul_zero a.1) rfl)
  exact LinearMap.congr_fun hL x

private lemma algActionEnd_one_baseChange {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] : (algActionEnd R A (1 : A)).baseChange B = LinearMap.id := by
  refine (TensorProduct.isBaseChange R _ B).algHom_ext _ _ fun ⟨x, f⟩ ↦ ?_
  have h1 : algActionEnd R A (1 : A) (x, f) = (x, f) := by ext <;> simp [algActionEnd]
  simp [TensorProduct.mk_apply, h1]

private lemma algActionEnd_zero_baseChange {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] : (algActionEnd R A (0 : A)).baseChange B = 0 := by
  refine (TensorProduct.isBaseChange R _ B).algHom_ext _ _ fun ⟨x, f⟩ ↦ ?_
  have h0 : algActionEnd R A (0 : A) (x, f) = 0 := by ext <;> simp [algActionEnd]
  simp [TensorProduct.mk_apply, h0]

private lemma dpProdBaseChangeEquiv_rTensor {R A₁ A₂ B C : Type u} [CommRing R] [CommRing A₁]
    [CommRing A₂] [Algebra R A₁] [Algebra R A₂] [CommRing B] [Algebra R B] [CommRing C]
    [Algebra R C] (f : B →ₐ[R] C) (x : B ⊗[R] ((A₁ × A₂) × Module.Dual R (A₁ × A₂))) :
    dpProdBaseChangeEquiv R A₁ A₂ C (f.toLinearMap.rTensor _ x) =
      (f.toLinearMap.rTensor _ (dpProdBaseChangeEquiv R A₁ A₂ B x).1,
        f.toLinearMap.rTensor _ (dpProdBaseChangeEquiv R A₁ A₂ B x).2) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [dpProdBaseChangeEquiv] | add _ _ hx hy => simp [map_add, hx, hy]

private noncomputable def splitDPPoint {R A₁ A₂ B : Type u} [CommRing R] [CommRing A₁]
    [CommRing A₂] [Algebra R A₁] [Algebra R A₂] [Module.Finite R A₁] [Module.Free R A₁]
    [Module.Finite R A₂] [Module.Free R A₂] [CommRing B] [Algebra R B] {g₁ g₂ : ℕ}
    (h₁ : Module.finrank R A₁ = g₁) (h₂ : Module.finrank R A₂ = g₂)
    (P : DPPoint R (A₁ × A₂) (g₁ + g₂) B) : DPPoint R A₁ g₁ B × DPPoint R A₂ g₂ B :=
  let e := dpProdBaseChangeEquiv R A₁ A₂ B; let N' := P.1.toSubmodule.map e.toLinearMap
  let N₁ := N'.comap (LinearMap.inl B _ _); let N₂ := N'.comap (LinearMap.inr B _ _)
  let Q₁ := _ ⧸ N₁; let Q₂ := _ ⧸ N₂
  have hP := (dpPointIdeal_eq_bot_iff P.1).mp P.2
  have hN'_eq : N' = N₁.prod N₂ := le_antisymm (fun ⟨u₁, u₂⟩ ⟨x, hx, hx_eq⟩ ↦ by
    have h10 : e (((algActionEnd R (A₁ × A₂) (1, 0)).baseChange B) x) ∈ N' := ⟨_, hP.2 _ hx, rfl⟩
    have h01 : e (((algActionEnd R (A₁ × A₂) (0, 1)).baseChange B) x) ∈ N' := ⟨_, hP.2 _ hx, rfl⟩
    rw [algActionEnd_dpProdBaseChangeEquiv, algActionEnd_one_baseChange,
      algActionEnd_zero_baseChange, show e x = (u₁, u₂) from hx_eq] at h10 h01
    exact Submodule.mem_prod.mpr ⟨by simpa [N₁] using h10, by simpa [N₂] using h01⟩)
    fun ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ↦ (show (u₁, u₂) = (u₁, 0) + (0, u₂) by simp) ▸ N'.add_mem hu₁ hu₂
  let ψ := (N₁.mkQ.prodMap N₂.mkQ) ∘ₗ e.toLinearMap
  have hψ_ker : LinearMap.ker ψ = P.1.toSubmodule := by
    ext x; simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply, Prod.mk_eq_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rw [← Submodule.mem_prod (p := N₁) (q := N₂), ← hN'_eq]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let eQ := (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective
    ((N₁.mkQ_surjective.prodMap N₂.mkQ_surjective).comp e.surjective))
  haveI : Module.Finite B (Q₁ × Q₂) := Module.Finite.equiv eQ
  haveI : Module.Projective B (Q₁ × Q₂) := Module.Projective.of_equiv eQ
  haveI := Module.Finite.of_surjective (LinearMap.fst B Q₁ Q₂) LinearMap.fst_surjective
  haveI := Module.Finite.of_surjective (LinearMap.snd B Q₁ Q₂) LinearMap.snd_surjective
  haveI := Module.Projective.of_split (LinearMap.inl B Q₁ Q₂) (LinearMap.fst B Q₁ Q₂) rfl
  haveI := Module.Projective.of_split (LinearMap.inr B Q₁ Q₂) (LinearMap.snd B Q₁ Q₂) rfl
  have hN₁_iso : N₁ ≤ ((canonicalSymplecticForm R A₁).baseChange B).orthogonal N₁ :=
    fun u₁ ⟨x, hx, hxe⟩ ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun v₁ ⟨y, hy, hye⟩ ↦ by
      have hxy := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hP.1 hx)) y hy
      rw [← canonicalSymplecticForm_dpProdBaseChangeEquiv y x, (show e y = (v₁, 0) from hye),
        (show e x = (u₁, 0) from hxe)] at hxy; simpa [LinearMap.BilinForm.prod_apply] using hxy
  have hN₂_iso : N₂ ≤ ((canonicalSymplecticForm R A₂).baseChange B).orthogonal N₂ :=
    fun u₂ ⟨x, hx, hxe⟩ ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun v₂ ⟨y, hy, hye⟩ ↦ by
      have hxy := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hP.1 hx)) y hy
      rw [← canonicalSymplecticForm_dpProdBaseChangeEquiv y x, (show e y = (0, v₂) from hye),
        (show e x = (0, u₂) from hxe)] at hxy; simpa [LinearMap.BilinForm.prod_apply] using hxy
  have hrk (p : PrimeSpectrum B) : Module.rankAtStalk Q₁ p = g₁ ∧ Module.rankAtStalk Q₂ p = g₂ := by
    have h1 : Module.rankAtStalk Q₁ p + Module.rankAtStalk Q₂ p = g₁ + g₂ := by
      rw [← Pi.add_apply, ← congrFun (Module.rankAtStalk_prod (R := B) Q₁ Q₂) p,
        ← congrFun (Module.rankAtStalk_eq_of_equiv eQ) p, P.1.rankAtStalk_eq p]
    have := h₁ ▸ finrank_le_rankAtStalk_of_isotropic N₁ hN₁_iso p
    have := h₂ ▸ finrank_le_rankAtStalk_of_isotropic N₂ hN₂_iso p; dsimp only [Q₁, Q₂] at *; omega
  have hN₁_stab : ∀ a : A₁, N₁ ∈ Module.End.invtSubmodule ((algActionEnd R A₁ a).baseChange B) :=
    fun a₁ u₁ ⟨x, hx, hxe⟩ ↦ by
      have hax : e (((algActionEnd R (A₁ × A₂) (a₁, 0)).baseChange B) x) ∈ N' := ⟨_, hP.2 _ hx, rfl⟩
      rw [algActionEnd_dpProdBaseChangeEquiv, algActionEnd_zero_baseChange,
        show e x = (u₁, 0) from hxe] at hax; simpa [N₁] using hax
  have hN₂_stab : ∀ a : A₂, N₂ ∈ Module.End.invtSubmodule ((algActionEnd R A₂ a).baseChange B) :=
    fun a₂ u₂ ⟨x, hx, hxe⟩ ↦ by
      have hax : e (((algActionEnd R (A₁ × A₂) (0, a₂)).baseChange B) x) ∈ N' := ⟨_, hP.2 _ hx, rfl⟩
      rw [algActionEnd_dpProdBaseChangeEquiv, algActionEnd_zero_baseChange,
        show e x = (0, u₂) from hxe] at hax; simpa [N₂] using hax
  let G₁ : Module.Grassmannian B _ g₁ := ⟨N₁, inferInstance, inferInstance, fun p ↦ (hrk p).1⟩
  let G₂ : Module.Grassmannian B _ g₂ := ⟨N₂, inferInstance, inferInstance, fun p ↦ (hrk p).2⟩
  (⟨G₁, (dpPointIdeal_eq_bot_iff G₁).mpr ⟨hN₁_iso, hN₁_stab⟩⟩,
    ⟨G₂, (dpPointIdeal_eq_bot_iff G₂).mpr ⟨hN₂_iso, hN₂_stab⟩⟩)

private noncomputable def prodDPPoint {R A₁ A₂ B : Type u} [CommRing R] [CommRing A₁]
    [CommRing A₂] [Algebra R A₁] [Algebra R A₂] [CommRing B] [Algebra R B] {g₁ g₂ : ℕ}
    (P₁ : DPPoint R A₁ g₁ B) (P₂ : DPPoint R A₂ g₂ B) : DPPoint R (A₁ × A₂) (g₁ + g₂) B :=
  let e := dpProdBaseChangeEquiv R A₁ A₂ B
  let N := (P₁.1.toSubmodule.prod P₂.1.toSubmodule).comap e.toLinearMap
  let ψ := (P₁.1.toSubmodule.mkQ.prodMap P₂.1.toSubmodule.mkQ) ∘ₗ e.toLinearMap
  have hψ_ker : LinearMap.ker ψ = N := by ext; simp [ψ, N, Submodule.mem_prod]
  let eQ := (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective
    ((P₁.1.toSubmodule.mkQ_surjective.prodMap P₂.1.toSubmodule.mkQ_surjective).comp e.surjective))
  let G : Module.Grassmannian B _ (g₁ + g₂) :=
    ⟨N, Module.Finite.equiv eQ.symm, Module.Projective.of_equiv eQ.symm, fun p ↦ by
      rw [congrFun (Module.rankAtStalk_eq_of_equiv eQ) p,
        congrFun (Module.rankAtStalk_prod (R := B) _ _) p, Pi.add_apply,
        P₁.1.rankAtStalk_eq p, P₂.1.rankAtStalk_eq p]⟩
  have hP₁ := (dpPointIdeal_eq_bot_iff P₁.1).mp P₁.2
  have hP₂ := (dpPointIdeal_eq_bot_iff P₂.1).mp P₂.2
  ⟨G, (dpPointIdeal_eq_bot_iff G).mpr ⟨fun x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr
    fun y hy ↦ by
      rw [← canonicalSymplecticForm_dpProdBaseChangeEquiv]
      have h1 := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hP₁.1 hx.1)) _ hy.1
      have h2 := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hP₂.1 hx.2)) _ hy.2
      simp only [LinearEquiv.coe_coe, e] at h1 h2; simp [LinearMap.BilinForm.prod_apply, h1, h2],
    fun a x hx ↦ by
      change (e _).1 ∈ _ ∧ (e _).2 ∈ _
      rw [algActionEnd_dpProdBaseChangeEquiv]; exact ⟨hP₁.2 a.1 hx.1, hP₂.2 a.2 hx.2⟩⟩⟩

private lemma dpPointToHom_map {R A B C : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] {g : ℕ} (f : B →ₐ[R] C)
    (P : DPPoint R A g B) :
    dpPointToHom ⟨Module.Grassmannian.map f P.1, by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩ =
      Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫ dpPointToHom P := by
  refine (cancel_mono (dpLocalModelIdeal R A g).subschemeι).1 ?_
  calc dpPointToHom ⟨Module.Grassmannian.map f P.1, _⟩ ≫ (dpLocalModelIdeal R A g).subschemeι
      = Module.Grassmannian.toSchemeHom (Module.Grassmannian.map f P.1) :=
        Module.Grassmannian.schemeIdealLocusHomEquiv_apply_comp_subschemeι _ _ _
    _ = Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫ Module.Grassmannian.toSchemeHom P.1 :=
        Module.Grassmannian.toSchemeHom_map _ _
    _ = Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫
          (dpPointToHom P ≫ (dpLocalModelIdeal R A g).subschemeι) := by
        rw [← Module.Grassmannian.schemeIdealLocusHomEquiv_apply_comp_subschemeι
          (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map P]; rfl
    _ = (Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫ dpPointToHom P) ≫
          (dpLocalModelIdeal R A g).subschemeι := (Category.assoc _ _ _).symm

/-- Product decomposition: for finite free `R`-algebras `A₁, A₂` of ranks `g₁, g₂`, isotropy
forces the rank split `(g₁, g₂)` automatically, yielding
`dpLocalModel R (A₁ × A₂) (g₁ + g₂) ≅ dpLocalModel R A₁ g₁ ×_{Spec R} dpLocalModel R A₂ g₂`. -/
theorem exists_iso_dpLocalModel_prod {R A₁ A₂ : Type u} [CommRing R] [CommRing A₁] [CommRing A₂]
    [Algebra R A₁] [Algebra R A₂] [Module.Finite R A₁] [Module.Free R A₁]
    [Module.Finite R A₂] [Module.Free R A₂] (g₁ g₂ : ℕ)
    (h₁ : Module.finrank R A₁ = g₁) (h₂ : Module.finrank R A₂ = g₂) :
    ∃ iso : dpLocalModel R (A₁ × A₂) (g₁ + g₂) ≅
        pullback (dpLocalModelToSpec R A₁ g₁) (dpLocalModelToSpec R A₂ g₂),
      iso.hom ≫ pullback.fst _ _ ≫ dpLocalModelToSpec R A₁ g₁ =
        dpLocalModelToSpec R (A₁ × A₂) (g₁ + g₂) := by
  let E (A : Type u) [CommRing A] [Algebra R A] (g : ℕ) (B : Type u) [CommRing B] [Algebra R B] :=
    Module.Grassmannian.schemeIdealLocusHomEquiv (dpPointIdeal (R := R) (A := A) (g := g))
      dpPointIdeal_map B
  have toSpec {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {g : ℕ}
      (P : DPPoint R A g B) : dpPointToHom P ≫ dpLocalModelToSpec R A g =
        Spec.map (CommRingCat.ofHom (algebraMap R B)) := (E A g B P).property
  have inj {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {g : ℕ} :
      Function.Injective (dpPointToHom (R := R) (A := A) (g := g) (B := B)) := fun _ _ h ↦
    (E A g B).injective (Subtype.ext h)
  have split_map {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
      (f : B →ₐ[R] C) (P : DPPoint R (A₁ × A₂) (g₁ + g₂) B) :
      splitDPPoint h₁ h₂ ⟨Module.Grassmannian.map f P.1,
        by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩ =
      (⟨Module.Grassmannian.map f (splitDPPoint h₁ h₂ P).1.1,
          by rw [dpPointIdeal_map, (splitDPPoint h₁ h₂ P).1.2, Ideal.map_bot]⟩,
       ⟨Module.Grassmannian.map f (splitDPPoint h₁ h₂ P).2.1,
          by rw [dpPointIdeal_map, (splitDPPoint h₁ h₂ P).2.2, Ideal.map_bot]⟩) := by
    refine Prod.ext (Subtype.ext <| (Module.Grassmannian.eq_of_le ?_).symm)
      (Subtype.ext <| (Module.Grassmannian.eq_of_le ?_).symm) <;>
      rw [Module.Grassmannian.map_toSubmodule_eq_span, Submodule.span_le] <;>
      rintro _ ⟨u, ⟨x, hx, hxe⟩, rfl⟩ <;> dsimp only [splitDPPoint] at hxe ⊢ <;>
      refine ⟨f.toLinearMap.rTensor _ x, Module.Grassmannian.rTensor_mem_map f hx, ?_⟩ <;>
      simp only [LinearEquiv.coe_coe, dpProdBaseChangeEquiv_rTensor]
    · rw [show dpProdBaseChangeEquiv R A₁ A₂ B x = (u, 0) from hxe]; rfl
    · rw [show dpProdBaseChangeEquiv R A₁ A₂ B x = (0, u) from hxe]; rfl
  obtain ⟨π₁, hπ₁⟩ := exists_dpHomOfPoints (fun B _ _ P ↦ dpPointToHom (splitDPPoint h₁ h₂ P).1)
    fun B C _ _ _ _ f P ↦ by rw [split_map, dpPointToHom_map]
  obtain ⟨π₂, hπ₂⟩ := exists_dpHomOfPoints (fun B _ _ P ↦ dpPointToHom (splitDPPoint h₁ h₂ P).2)
    fun B C _ _ _ _ f P ↦ by rw [split_map, dpPointToHom_map]
  have hw₁ : π₁ ≫ dpLocalModelToSpec R A₁ g₁ = dpLocalModelToSpec R (A₁ × A₂) (g₁ + g₂) :=
    dpHom_ext fun B _ _ P ↦ by rw [← Category.assoc, hπ₁, toSpec, toSpec]
  have hw₂ : π₂ ≫ dpLocalModelToSpec R A₂ g₂ = dpLocalModelToSpec R (A₁ × A₂) (g₁ + g₂) :=
    dpHom_ext fun B _ _ P ↦ by rw [← Category.assoc, hπ₂, toSpec, toSpec]
  have hp : IsPullback π₁ π₂ (dpLocalModelToSpec R A₁ g₁) (dpLocalModelToSpec R A₂ g₂) := by
    refine Scheme.isPullback_of_forall_spec (hw₁.trans hw₂.symm) fun B a b hab ↦ ?_
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ dpLocalModelToSpec R A₁ g₁)
    let _ : Algebra R B := φ.hom.toAlgebra
    have ha : a ≫ dpLocalModelToSpec R A₁ g₁ = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
      rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    have ofSpec {A : Type u} [CommRing A] [Algebra R A] {g : ℕ}
        (c : Spec (.of B) ⟶ dpLocalModel R A g)
        (hc : c ≫ dpLocalModelToSpec R A g = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
        ∃ P : DPPoint R A g B, dpPointToHom P = c :=
      ⟨(E A g B).symm ⟨c, hc⟩, congrArg Subtype.val ((E A g B).apply_symm_apply ⟨c, hc⟩)⟩
    have split_prod (P₁ : DPPoint R A₁ g₁ B) (P₂ : DPPoint R A₂ g₂ B) :
        splitDPPoint h₁ h₂ (prodDPPoint P₁ P₂) = (P₁, P₂) := by
      let e := dpProdBaseChangeEquiv R A₁ A₂ B
      refine Prod.ext (Subtype.ext <| (Module.Grassmannian.eq_of_le fun u₁ hu₁ ↦ ?_).symm)
        (Subtype.ext <| (Module.Grassmannian.eq_of_le fun u₂ hu₂ ↦ ?_).symm) <;> dsimp [splitDPPoint]
      · exact ⟨e.symm (u₁, 0), by change _ ∈ _ ∧ _ ∈ _; simp [e, hu₁], by simp [e]⟩
      · exact ⟨e.symm (0, u₂), by change _ ∈ _ ∧ _ ∈ _; simp [e, hu₂], by simp [e]⟩
    obtain ⟨P₁, rfl⟩ := ofSpec a ha; obtain ⟨P₂, rfl⟩ := ofSpec b (hab.symm.trans ha)
    refine ⟨dpPointToHom (prodDPPoint P₁ P₂), ⟨by rw [hπ₁, split_prod], by rw [hπ₂, split_prod]⟩,
      fun c' ⟨hc'₁, hc'₂⟩ ↦ ?_⟩
    obtain ⟨P', rfl⟩ := ofSpec c' (by rw [← hw₁, ← Category.assoc, hc'₁, ha])
    have prod_split : prodDPPoint (splitDPPoint h₁ h₂ P').1 (splitDPPoint h₁ h₂ P').2 = P' := by
      refine Subtype.ext <| (Module.Grassmannian.eq_of_le fun x hx ↦ ?_).symm
      have hP := (dpPointIdeal_eq_bot_iff P'.1).mp P'.2
      dsimp only [prodDPPoint, splitDPPoint]; change _ ∈ _ ∧ _ ∈ _
      refine ⟨⟨_, hP.2 (1, 0) hx, ?_⟩, ⟨_, hP.2 (0, 1) hx, ?_⟩⟩ <;>
        rw [LinearEquiv.coe_coe, algActionEnd_dpProdBaseChangeEquiv, algActionEnd_one_baseChange,
          algActionEnd_zero_baseChange] <;> rfl
    rw [← prod_split, (inj (by rw [← hπ₁, hc'₁]) : (splitDPPoint h₁ h₂ P').1 = P₁),
      (inj (by rw [← hπ₂, hc'₂]) : (splitDPPoint h₁ h₂ P').2 = P₂)]
  exact ⟨hp.isoPullback, by rw [hp.isoPullback_hom_fst_assoc, hw₁]⟩

end Lib.HilbertModularForms.Geometry.DelignePappas