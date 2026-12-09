module

public import Lib.HilbertGalois.Carayol.CarayolFlatClosure
public import Lib.HilbertGalois.Carayol.CarayolThetaClosure
public import Lib.Shimura.ThetaModuli.FamilyFromPoints

/-!
# Universal `4g`-dimensional `𝒪_B`-abelian scheme `A → M_{D, E_d}` from flat theta closure

Upgrades `New.Variety.ThetaNull.IsFlatClosure` from `CarayolThetaClosure` into a `4g`-dimensional
abelian scheme `A → M` carrying both `New.ModuleObj (𝓞 E_d) A` and left `𝒪_D`-endomorphisms:
* extends linear-combination morphisms `G l : A ⊗ A ⟶ A` and Picard class equalities from dense
  complex fibres via `New.Variety.ThetaNull.exists_isLinearSystem` & `IsLocalCombination`
  (the PEL-free core of `FamilyFromPoints.exists_maps_of_riemann_relation`),
* installs `New.IsAbelianScheme A`, `New.ModuleObj (𝓞 E_d) A`, and `New.IsLinear (fD q)` for
  `q ∈ 𝒪.carrier` via `New.exists_isAbelianScheme`,
* proves `SmoothOfRelativeDimension (4g) A.hom` and constructs `CarayolFlatClosureDatum`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section UniversalAbelian

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **PEL-free morphism extension from `IsLocalCombination`**: on a projective family
`(A, N)` over `S` with dense fibre points `e : ∀ i, V → (Over.mk (η i) ⟶ A)` having coordinates
`θ i`, if `ψ : L → (A ⊗ A ⟶ A)` realizes maps `q l` on `V × V` and the product coordinates of `p l`
and `q l` are mutual local regular combinations (`IsLocalCombination`), then every `p l` extends
to a morphism `G l : A ⊗ A ⟶ A` with matching total Picard class `∑ [G_l^* N] = ∑ [ψ_l^* N]`. -/
theorem exists_carayol_maps_of_localCombination {S : Scheme} {J κ L Q : Type}
    [Fintype J] [Fintype L] [Fintype Q]
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {A : Over S} {N : New.LineBundle A.left J} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, carayolTangentSpace F → (Over.mk (η i) ⟶ A)}
    {θ : κ → carayolTangentSpace F → J → ℂ}
    (he_coords : ∀ (i : κ) (z : carayolTangentSpace F),
      N.IsHomogeneousCoords (e i z).left (θ i z))
    (he_pairs : New.IsSeparatingFamily fun s : (κ × carayolTangentSpace F) × carayolTangentSpace F ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {p q : L → κ → carayolTangentSpace F → carayolTangentSpace F → carayolTangentSpace F}
    (ψ : L → (A ⊗ A ⟶ A))
    (hψ : ∀ (l : L) (i : κ) (y z : carayolTangentSpace F),
      lift (e i z) (e i y) ≫ ψ l = e i (q l i z y))
    (h_pq : New.Variety.ThetaNull.IsLocalCombination Q
      (fun s : (κ × carayolTangentSpace F) × carayolTangentSpace F ↦
        (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
      (fun s (μ : L → J) ↦ ∏ l : L, θ s.1.1 (p l s.1.1 s.2 s.1.2) (μ l))
      (fun s (μ : L → J) ↦ ∏ l : L, θ s.1.1 (q l s.1.1 s.2 s.1.2) (μ l)))
    (h_qp : New.Variety.ThetaNull.IsLocalCombination Q
      (fun s : (κ × carayolTangentSpace F) × carayolTangentSpace F ↦
        (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
      (fun s (μ : L → J) ↦ ∏ l : L, θ s.1.1 (q l s.1.1 s.2 s.1.2) (μ l))
      (fun s (μ : L → J) ↦ ∏ l : L, θ s.1.1 (p l s.1.1 s.2 s.1.2) (μ l))) :
    ∃ G : L → (A ⊗ A ⟶ A),
      (∀ (l : L) (i : κ) (y z : carayolTangentSpace F),
        lift (e i z) (e i y) ≫ G l = e i (p l i z y)) ∧
      (New.LineBundle.pi fun l : L ↦ N.pull (G l).left).picClass =
        (New.LineBundle.pi fun l : L ↦ N.pull (ψ l).left).picClass := by
  classical
  have _ := ‹NumberField.IsTotallyReal F›
  have _ := ‹Algebra F New.Ω›
  have h_proper : IsProper A.hom := hN.isProper
  have isProper_fin : ∀ n : ℕ, IsProper (∏ᶜ fun _ : Fin n ↦ A).hom := by
    intro n
    induction n with
    | zero =>
      let e : (∏ᶜ fun _ : Fin 0 ↦ A) ≅ 𝟙_ (Over S) :=
        { hom := toUnit _
          inv := Limits.Pi.lift (fun i ↦ Fin.elim0 i)
          hom_inv_id := Limits.Pi.hom_ext _ _ (fun i ↦ Fin.elim0 i)
          inv_hom_id := toUnit_unique _ _ }
      rw [← Over.w e.hom]
      have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
      have : IsProper (𝟙_ (Over S)).hom := inferInstanceAs (IsProper (𝟙 S))
      exact (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom.left _).mpr inferInstance
    | succ n ih =>
      let e : (∏ᶜ fun _ : Fin (n + 1) ↦ A) ≅ A ⊗ (∏ᶜ fun _ : Fin n ↦ A) :=
        { hom := lift (Limits.Pi.π _ 0) (Limits.Pi.lift fun i ↦ Limits.Pi.π _ i.succ)
          inv := Limits.Pi.lift (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ Limits.Pi.π _ i)
          hom_inv_id := Limits.Pi.hom_ext _ _ (Fin.cases (by simp) (by simp))
          inv_hom_id := hom_ext _ _ (by simp) (Limits.Pi.hom_ext _ _ (by simp)) }
      have : IsProper (A ⊗ (∏ᶜ fun _ : Fin n ↦ A)).hom := by
        simpa using
          (inferInstance : IsProper (Limits.pullback.fst A.hom (∏ᶜ fun _ : Fin n ↦ A).hom ≫ A.hom))
      rw [← Over.w e.hom]
      have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
      exact (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom.left _).mpr inferInstance
  have : IsProper (∏ᶜ fun _ : L ↦ A).hom := by
    have := isProper_fin (Fintype.card L)
    let e : (∏ᶜ fun _ : L ↦ A) ≅ (∏ᶜ fun _ : Fin (Fintype.card L) ↦ A) :=
      { hom := Limits.Pi.lift fun i ↦ Limits.Pi.π _ ((Fintype.equivFin L).symm i)
        inv := Limits.Pi.lift fun l ↦ Limits.Pi.π _ (Fintype.equivFin L l)
        hom_inv_id := Limits.Pi.hom_ext _ _ (fun l ↦ by simp)
        inv_hom_id := Limits.Pi.hom_ext _ _ (fun i ↦ by simp) }
    rw [← Over.w e.hom]
    have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
    exact (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom.left _).mpr inferInstance
  have hψ_coords (s : (κ × carayolTangentSpace F) × carayolTangentSpace F) (l : L) :
      (N.pull (ψ l).left).IsHomogeneousCoords (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left
        (θ s.1.1 (q l s.1.1 s.2 s.1.2)) := by
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, hψ]
    exact he_coords s.1.1 _
  obtain ⟨M, hM, hM_coords, hM_class⟩ :=
    New.Variety.ThetaNull.exists_isLinearSystem he_pairs (.pi fun l ↦ hN.isLinearSystem.pull _)
      (fun s ↦ .pi (hψ_coords s)) h_pq h_qp
  obtain ⟨G, hG, hG_pull⟩ := he_pairs.exists_map_of_coords
    (p := fun s ↦ Limits.Pi.lift fun l ↦ e s.1.1 (p l s.1.1 s.2 s.1.2))
    hM (New.LineBundle.isProjEmbedding_pi (Limits.Pi.π _) (fun _ ↦ hN) (Limits.Pi.hom_ext _ _))
    hM_coords fun s ↦ by
      refine New.LineBundle.IsHomogeneousCoords.pi (A := .of ℂ)
        (v := fun l k ↦ θ s.1.1 (p l s.1.1 s.2 s.1.2) k) fun l ↦ ?_
      simpa [← Over.comp_left, New.LineBundle.IsHomogeneousCoords.pull_iff] using
        he_coords s.1.1 (p l s.1.1 s.2 s.1.2)
  refine ⟨fun l ↦ G ≫ Limits.Pi.π _ l, fun l i y z ↦ ?_, ?_⟩
  · rw [← Category.assoc, hG ((i, y), z), Limits.Pi.lift_comp_π]
  · rw [← hM_class, ← hG_pull]
    simp [← New.LineBundle.pull_comp, New.LineBundle.pull_pi]

/-- Given a flat projective theta closure `A → M` whose complex fibres carry `m`, `o`, `fE`
(`𝓞 E_d`-action), and `fD` (`𝒪_D`-action) compatible with linear operators on `carayolTangentSpace F`,
invokes `New.exists_isAbelianScheme` to upgrade `A` to a `4g`-dimensional `𝓞 E_d`-abelian scheme
with additive `𝒪_D`-endomorphisms commuting with `𝓞 E_d`. -/
theorem exists_carayol_abelianScheme_of_maps {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R)
    {M : Over (Spec (CommRingCat.of R))} [AlgebraicGeometry.IsReduced M.left]
    [IsLocallyNoetherian M.left]
    {ι : Type} [Finite ι] (j : ι → C.κ)
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_dense : New.IsDenseFamily fun a : ι ↦ η (j a))
    {A : Over M.left} {N : New.LineBundle A.left C.J}
    {e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A)}
    (hfc : New.Variety.ThetaNull.IsFlatClosure C.fiberCoords N e)
    {Fcm : C.κ → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    {fE : 𝓞 (cmCompositum F d) → (A ⟶ A)}
    (hfE : ∀ (c : 𝓞 (cmCompositum F d)) (n : C.κ) (z : carayolTangentSpace F),
      e n z ≫ fE c = e n (Fcm n c z))
    {fD : 𝒪.carrier → (A ⟶ A)}
    {FD : C.κ → 𝒪.carrier → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hfD : ∀ (q : 𝒪.carrier) (n : C.κ) (z : carayolTangentSpace F),
      e n z ≫ fD q = e n (FD n q z))
    (hcomm : ∀ (n : C.κ) (q : 𝒪.carrier) (c : 𝓞 (cmCompositum F d)) (z : carayolTangentSpace F),
      FD n q (Fcm n c z) = Fcm n c (FD n q z))
    (m : A ⊗ A ⟶ A) (o : 𝟙_ (Over M.left) ⟶ A)
    (hm : ∀ (n : C.κ) (y z : carayolTangentSpace F), e n (y + z) = lift (e n y) (e n z) ≫ m)
    (ho : ∀ n : C.κ, toUnit (Over.mk (η n)) ≫ o = e n 0) :
    ∃ (_ : New.IsAbelianScheme A) (_ : New.ModuleObj (𝓞 (cmCompositum F d)) A)
      (ε : ∀ n : C.κ, carayolTangentSpace F →+ (Over.mk (η n) ⟶ A)),
      (e = fun n z ↦ ε n z) ∧
      (∀ (c : 𝓞 (cmCompositum F d)) (n : C.κ) (z : carayolTangentSpace F),
        c • e n z = e n (Fcm n c z)) ∧
      (∀ q : 𝒪.carrier, New.IsLinear (R := 𝓞 (cmCompositum F d)) (fD q)) := by
  have : IsProper A.hom := hfc.isProjEmbedding.isProper
  have : Flat A.hom := hfc.flat
  obtain ⟨hAb, hMod, ε, rfl, he_smul⟩ := New.exists_isAbelianScheme j hη_dense
    hfc.isSeparatingFamily_fibre hfc.isSeparatingFamily hfc.allSpecializeTo_isReduced hfE m o hm ho
  beta_reduce at hfD he_smul
  let := hAb
  let := hMod
  have h_pairs : New.IsSeparatingFamily fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦
      (lift (ε s.1.1 s.2) (ε s.1.1 s.1.2)).left :=
    hfc.isSeparatingFamily.prod (y := fun s : C.κ × carayolTangentSpace F ↦ ε s.1 s.2)
      (e := fun s : C.κ × carayolTangentSpace F ↦ ε s.1) hη_dense hfc.isSeparatingFamily.left
      fun s ↦ (hfc.isSeparatingFamily_fibre s.1).right
  refine ⟨hAb, hMod, ε, rfl, he_smul, fun q ↦ ?_⟩
  have : New.IsAdditive (fD q) := by
    refine New.isAdditive_of_universal (h_pairs.hom_ext fun s ↦ ?_)
    have h_lhs : lift (ε s.1.1 s.2) (ε s.1.1 s.1.2) ≫ (fst A A + snd A A) ≫ fD q =
        (ε s.1.1 s.2 + ε s.1.1 s.1.2) ≫ fD q := by
      rw [← Category.assoc, AddMonObj.comp_add, lift_fst, lift_snd]
    have h_rhs : lift (ε s.1.1 s.2) (ε s.1.1 s.1.2) ≫ (fst A A ≫ fD q + snd A A ≫ fD q) =
        ε s.1.1 s.2 ≫ fD q + ε s.1.1 s.1.2 ≫ fD q := by
      rw [AddMonObj.comp_add, ← Category.assoc, ← Category.assoc, lift_fst, lift_snd]
    rw [h_lhs, h_rhs, ← map_add, hfD, map_add, map_add, ← hfD, ← hfD]
  refine ⟨fun c ↦ hfc.isSeparatingFamily.hom_ext fun s ↦ ?_⟩
  rw [← Category.assoc, New.ModuleObj.comp_smul, Category.comp_id,
    he_smul, hfD, hcomm, ← he_smul, ← hfD, New.ModuleObj.comp_smul]

/-- Smoothness of relative dimension `4g = carayolAbelianDim F` for `A → M` read off from a dense
family of complex fibre points (wrapping `New.AddObj.smoothOfRelativeDimension_of_fibres`). -/
theorem carayol_abelianScheme_smoothOfRelativeDimension {S : Scheme} {κ : Type}
    {A : Over S} [New.IsAbelianScheme A]
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {y : ∀ i : κ, Over.mk (η i) ⟶ A}
    (hy : New.IsDenseFamily fun i : κ ↦ (y i).left)
    (hfib_dim : ∀ (i : κ) (n : ℕ),
      SmoothOfRelativeDimension n (Limits.pullback.snd A.hom (η i)) →
      n = carayolAbelianDim F) :
    SmoothOfRelativeDimension (carayolAbelianDim F) A.hom := by
  have _ := ‹NumberField.IsTotallyReal F›
  have _ := ‹Algebra F New.Ω›
  exact New.AddObj.smoothOfRelativeDimension_of_fibres hy hfib_dim

/-- Packages a flat projective reduced base `M → Spec R` with dense complex points `η` and
`4g`-dimensional `𝓞 E_d`-abelian scheme `A → M` into `CarayolFlatClosureDatum F E_d R`. -/
def mkCarayolFlatClosureDatum {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (M : Over (Spec (CommRingCat.of R)))
    [IsProper M.hom] [Flat M.hom] [AlgebraicGeometry.IsReduced M.left]
    [New.Variety.HasProjEmbedding M.hom]
    (PtIdx : Type) (complexPts : PtIdx → (Spec (CommRingCat.of ℂ) ⟶ M.left))
    (separating : New.IsSeparatingFamily complexPts)
    (univAb : Over M.left) [New.IsAbelianScheme univAb]
    [New.ModuleObj (𝓞 (cmCompositum F d)) univAb]
    (smooth_univAb : SmoothOfRelativeDimension (carayolAbelianDim F) univAb.hom) :
    CarayolFlatClosureDatum F (cmCompositum F d) R where
  base := M
  PtIdx := PtIdx
  complexPts := complexPts
  separating := separating
  univAb := univAb
  smooth_univAb := smooth_univAb

end UniversalAbelian

end Lib.HilbertGalois.Carayol
