module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Carayol CM Realization Helpers (Part 2): Central Character Decomposition

Proves `exists_indefQuatForm_with_centralChar`: decomposes any nonzero eigenform
`f_D ∈ IndefQuatForms D τ₀ hsplit w K` (with `(a_T, a_S)` Hecke eigenvalues outside `S`) into a
nonzero form `f_D'` with the same eigenvalues and a central algebraic Hecke character
`ω_D : New.AlgHeckeChar F` unramified at split places outside `S` matching `a_S`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CommonEigenvector

universe u_vec

private lemma exists_common_eigenvector_of_comm {W : Type u_vec} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] [Nontrivial W] {ι : Type*} (T : ι → Module.End ℂ W)
    (hcomm : ∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) :
    ∃ v : W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  classical
  have hstrong : ∀ n : ℕ, ∀ (U : Type u_vec) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
      [Nontrivial U], Module.finrank ℂ U ≤ n →
      ∀ (S : ι → Module.End ℂ U), (∀ i j, S i ∘ₗ S j = S j ∘ₗ S i) →
      ∃ v : U, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, S i v = c • v := by
    intro n
    induction n with
    | zero =>
      intro U _ _ _ hU hle
      exfalso
      have : 0 < Module.finrank ℂ U := Module.finrank_pos
      omega
    | succ n ih =>
      intro U _ _ _ hU hle S hScomm
      by_cases hscal : ∀ i, ∃ c : ℂ, S i = c • LinearMap.id
      · obtain ⟨v, hv⟩ := exists_ne (0 : U)
        refine ⟨v, hv, fun i ↦ ?_⟩
        obtain ⟨c, hc⟩ := hscal i
        exact ⟨c, by simp [hc]⟩
      · push Not at hscal
        obtain ⟨i₀, hi₀⟩ := hscal
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (S i₀)
        let K₀ : Submodule ℂ U := LinearMap.ker (S i₀ - μ • LinearMap.id)
        have hK₀_nontriv : Nontrivial K₀ := by
          obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
          have hv_ker : v ∈ K₀ := LinearMap.mem_ker.mpr <| by
            change S i₀ v - μ • v = 0; rw [hv.apply_eq_smul, sub_self]
          exact ⟨⟨⟨v, hv_ker⟩, 0, fun h ↦ hv.right (congrArg Subtype.val h)⟩⟩
        have hK₀_ne_top : K₀ ≠ ⊤ := fun htop ↦ hi₀ μ (LinearMap.ext fun v ↦ by
          have hv : v ∈ K₀ := htop ▸ Submodule.mem_top
          exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
        have hK₀_lt : Module.finrank ℂ K₀ < Module.finrank ℂ U :=
          Submodule.finrank_lt hK₀_ne_top
        let S_sub (i : ι) : Module.End ℂ K₀ :=
          { toFun := fun x ↦ ⟨S i x.1, LinearMap.mem_ker.mpr <| by
              change S i₀ (S i x.1) - μ • S i x.1 = 0
              have hx : S i₀ x.1 = μ • x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
              have hc : S i₀ (S i x.1) = S i (S i₀ x.1) :=
                LinearMap.congr_fun (hScomm i₀ i) x.1
              rw [hc, hx, map_smul, sub_self]⟩
            map_add' := fun x y ↦ Subtype.ext (map_add (S i) x.1 y.1)
            map_smul' := fun r x ↦ Subtype.ext (map_smul (S i) r x.1) }
        have hSsub_comm : ∀ i j, S_sub i ∘ₗ S_sub j = S_sub j ∘ₗ S_sub i := fun i j ↦
          LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hScomm i j) x.1)
        obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ :=
          ih K₀ (Nat.lt_succ_iff.mp (hK₀_lt.trans_le hle)) S_sub hSsub_comm
        refine ⟨v₀.1, fun h ↦ hv₀_ne (Subtype.ext h), fun i ↦ ?_⟩
        obtain ⟨c, hc⟩ := hv₀_eig i
        exact ⟨c, congrArg Subtype.val hc⟩
  exact hstrong (Module.finrank ℂ W) W le_rfl T hcomm

end CommonEigenvector

section CentralCharExtraction

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolQuatScalarUnit_eq_quatScalarAdelic (D : QuatAlg F) (c : (New.𝔸f F)ˣ) :
    carayolQuatScalarUnit D c = quatScalarAdelic D c := rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma diagAtPlace_same_eq_scalar' {D : QuatAlg F} (v : New.FinPlace F)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (u : (New.LocField v)ˣ) :
    D.diagAtPlace v φ u u = carayolQuatScalarUnit D (New.locIdele v u) := by
  classical
  have hcomp (x y : D.QuatAdelic) (h : ∀ w', D.evalAt w' x = D.evalAt w' y) : x = y := by
    apply Units.ext
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      · ext1 w'
        have hw := congrArg Units.val (h w')
        first
        | exact congrArg QuaternionAlgebra.re hw
        | exact congrArg QuaternionAlgebra.imI hw
        | exact congrArg QuaternionAlgebra.imJ hw
        | exact congrArg QuaternionAlgebra.imK hw
  refine hcomp _ _ fun w' ↦ ?_
  by_cases hw : w' = v
  · subst hw
    apply Units.ext
    have hev : (D.evalAt w' (D.diagAtPlace w' φ u u)).val = φ.symm (TauCeti.diagGL ![u, u]).val :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele w' _) w' = _; simp)
        (by change New.singleAdele w' _ w' = _; simp) (by change New.singleAdele w' _ w' = _; simp)
        (by change New.singleAdele w' _ w' = _; simp)
    have hloc : (D.evalAt w' (carayolQuatScalarUnit D (New.locIdele w' u))).val = ⟨u.val, 0, 0, 0⟩ :=
      QuaternionAlgebra.ext (New.locIdele_apply_self w' u) rfl rfl rfl
    rw [hev, hloc, show (TauCeti.diagGL ![u, u]).val = algebraMap (New.LocField w') _ u.val from by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal], φ.symm.commutes]
    rfl
  · apply Units.ext
    have hev : (D.evalAt w' (D.diagAtPlace v φ u u)).val = 1 :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele v _) w' = 1; simp [hw])
        (by change New.singleAdele v _ w' = 0; simp [hw]) (by change New.singleAdele v _ w' = 0; simp [hw])
        (by change New.singleAdele v _ w' = 0; simp [hw])
    have hloc : (D.evalAt w' (carayolQuatScalarUnit D (New.locIdele v u))).val = 1 :=
      QuaternionAlgebra.ext (New.locIdele_apply_of_ne hw u) rfl rfl rfl
    rw [hev, hloc]

omit [Algebra F New.Ω] in
private lemma scalarRightTranslate_mem_indefQuatForms {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) (c : (New.𝔸f F)ˣ) :
    (fun z g ↦ f z (g * carayolQuatScalarUnit D c)) ∈ IndefQuatForms D τ₀ hsplit w K := by
  refine ⟨fun γ hγ g z ↦ ?_, fun u hu z g ↦ ?_, fun g idx ↦ ?_⟩
  · have heq := hf.1 γ hγ (g * carayolQuatScalarUnit D c) z
    have hmul : D.diagEmb γ * (g * carayolQuatScalarUnit D c) =
        (D.diagEmb γ * g) * carayolQuatScalarUnit D c := by group
    simpa [hmul] using heq
  · dsimp only
    rw [mul_assoc, carayolQuatScalarUnit_eq_quatScalarAdelic, quatScalarAdelic_comm D c u, ← mul_assoc]
    exact hf.2.1 u hu z (g * quatScalarAdelic D c)
  · exact hf.2.2 (g * carayolQuatScalarUnit D c) idx

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma scalarRightTranslate_heckeT {D : QuatAlg F} {v : New.FinPlace F}
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hmax : IsMaximalCompactAt D K v φ_v)
    {τ₀ : InfinitePlace F} {w : QuatWeight F}
    (f : IndefQuatFn D τ₀ w)
    (hfK : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f z (g * u) = f z g)
    (c : (New.𝔸f F)ˣ) :
    indefQuatHeckeT D v φ_v K (fun z g ↦ f z (g * carayolQuatScalarUnit D c)) =
      fun z g ↦ indefQuatHeckeT D v φ_v K f z (g * carayolQuatScalarUnit D c) := by
  classical
  have hfK' : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic),
      f z (g * u * carayolQuatScalarUnit D c) = f z (g * carayolQuatScalarUnit D c) := by
    intro u hu z g
    rw [mul_assoc, carayolQuatScalarUnit_eq_quatScalarAdelic, quatScalarAdelic_comm D c u,
      ← mul_assoc, hfK u hu]
  ext z g i
  rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ_v hmax _ hfK',
    indefQuatHeckeT_eq_sum_carayolDim1Subspace D v φ_v hmax f hfK]
  simp only [Finset.sum_apply]
  congr 1; funext L
  rw [mul_assoc, carayolQuatScalarUnit_eq_quatScalarAdelic, quatScalarAdelic_comm D c _, ← mul_assoc]

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma scalarRightTranslate_diagS {D : QuatAlg F} {v : New.FinPlace F}
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {τ₀ : InfinitePlace F} {w : QuatWeight F}
    (f : IndefQuatFn D τ₀ w) (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) :
    quatRightTranslate (D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v))
        (fun g ↦ f z (g * carayolQuatScalarUnit D c)) =
      fun g ↦ quatRightTranslate (D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v))
        (f z) (g * carayolQuatScalarUnit D c) := by
  ext g i
  dsimp [quatRightTranslate]
  rw [mul_assoc, carayolQuatScalarUnit_eq_quatScalarAdelic, quatScalarAdelic_comm D c _, ← mul_assoc]

omit [Algebra F New.Ω] in
/-- Decomposes a nonzero `f_D ∈ IndefQuatForms D τ₀ hsplit w K` (with `(a_T, a_S)` eigenvalues
outside `S`) into a nonzero form `f_D'` with the same eigenvalues and a central Hecke character
`ω_D : New.AlgHeckeChar F` unramified at split places outside `S` matching `a_S`. -/
theorem exists_indefQuatForm_with_centralChar {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {k : ℕ} {w : QuatWeight F} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_wt : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (S : Finset (New.FinPlace F))
    (hK_max : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv))
    {f_D : IndefQuatFn D τ₀ w} (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (ha_T : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D)
    (ha_S : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (f_D z) =
        a_S v • f_D z) :
    ∃ (f_D' : IndefQuatFn D τ₀ w) (ω_D : New.AlgHeckeChar F),
      f_D' ∈ IndefQuatForms D τ₀ hsplit w K ∧
      f_D' ≠ 0 ∧
      (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
        indefQuatHeckeT D v (φ v hv) K f_D' = a_T v • f_D') ∧
      (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
        quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (f_D' z) =
          a_S v • f_D' z) ∧
      (∀ (c : (New.𝔸f F)ˣ) z g,
        f_D' z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D' z g) ∧
      (∀ v : New.FinPlace F, v ∉ S → D.IsSplitAtFinPlace v → New.CharUnramifiedAt ω_D.val.1 v) ∧
      (∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S →
        (ω_D.val.1 (New.locIdele v (New.uniformizer v)) : ℂ) = a_S v) := by
  classical
  let V := IndefQuatForms D τ₀ hsplit w K
  let R_op (c : (New.𝔸f F)ˣ) : V →ₗ[ℂ] V :=
    { toFun := fun f ↦ ⟨fun z g ↦ f.1 z (g * carayolQuatScalarUnit D c),
        scalarRightTranslate_mem_indefQuatForms f.2 c⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f₀ : V := ⟨f_D, hf_D⟩
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun c ↦ R_op c f₀)
  have hf₀_mem : f₀ ∈ W := Submodule.subset_span ⟨1, Subtype.ext (by simp [R_op, f₀])⟩
  have : Nontrivial W := ⟨⟨⟨f₀, hf₀_mem⟩, 0, fun h ↦ hf_ne (congrArg (fun x : W ↦ x.1.1) h)⟩⟩
  let U_K : Subgroup (New.𝔸f F)ˣ := K.comap (carayolQuatScalarUnit D)
  have hU_K_open : IsOpen (U_K : Set (New.𝔸f F)ˣ) := hKo.preimage (continuous_quatScalarAdelic D)
  let H₀ : Subgroup (New.𝔸f F)ˣ := U_K ⊔ (New.principalIdele (K := F)).range
  have hH₀_open : IsOpen (H₀ : Set (New.𝔸f F)ˣ) := Subgroup.isOpen_mono le_sup_left hU_K_open
  have hH₀_fin : H₀.FiniteIndex :=
    New.finiteIndex_idele_subgroup_of_isOpen H₀ hH₀_open fun x _ ↦ Subgroup.mem_sup_right ⟨x, rfl⟩
  let _ : Finite ((New.𝔸f F)ˣ ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype ((New.𝔸f F)ˣ ⧸ H₀) := Fintype.ofFinite _
  have : Module.Finite ℂ W := by
    refine Module.Finite.of_fg ?_
    let S_span : Finset W := Finset.univ.image fun q : (New.𝔸f F)ˣ ⧸ H₀ ↦
      ⟨R_op q.out f₀, Submodule.subset_span ⟨q.out, rfl⟩⟩
    have htop : Submodule.span ℂ (S_span : Set W) = ⊤ := by
      refine top_unique fun x _ ↦ ?_
      have hx : x.1 ∈ W := x.2
      refine Submodule.span_induction
        (p := fun y hy ↦ (⟨y, hy⟩ : W) ∈ Submodule.span ℂ (S_span : Set W))
        (fun y ⟨c, hc⟩ ↦ ?_) (Submodule.zero_mem _)
        (fun y₁ y₂ h₁ h₂ ih₁ ih₂ ↦ by simpa [AddSubmonoid.mk_add_mk] using Submodule.add_mem _ ih₁ ih₂)
        (fun r y hy ih ↦ by simpa [Submodule.coe_smul] using Submodule.smul_mem _ r ih) hx
      rcases hc with rfl
      let q : (New.𝔸f F)ˣ ⧸ H₀ := QuotientGroup.mk c
      have hquot : q.out⁻¹ * c ∈ H₀ :=
        H₀.inv_mem (QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq' q).symm))
          |> fun h ↦ by simpa [mul_inv_rev] using h
      obtain ⟨u, hu, _, ⟨a, rfl⟩, hua⟩ := Subgroup.mem_sup.mp hquot
      have hc_eq : c = u * New.principalIdele a * q.out := by
        calc c = q.out * (q.out⁻¹ * c) := by group
          _ = q.out * (u * New.principalIdele a) := by rw [← hua]
          _ = u * New.principalIdele a * q.out := by simp [mul_comm]
      let lam : ℂ := ∏ τ : InfinitePlace F, (τ.embedding a.val) ^ ((k : ℤ) - 2)
      have hR_eq : R_op c f₀ = lam • R_op q.out f₀ := by
        apply Subtype.ext; ext z g i
        dsimp only [R_op, LinearMap.coe_mk, AddHom.coe_mk, f₀, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul]
        have hmul_g : g * carayolQuatScalarUnit D (u * New.principalIdele a * q.out) =
            (D.diagEmb (centralUnit D a) * (g * carayolQuatScalarUnit D q.out)) *
              carayolQuatScalarUnit D u := by
          simp only [map_mul, carayolQuatScalarUnit_eq_quatScalarAdelic]
          rw [quatScalarAdelic_principalIdele]
          rw [mul_assoc (quatScalarAdelic D u) (D.diagEmb (centralUnit D a)) (quatScalarAdelic D q.out)]
          rw [← quatScalarAdelic_comm D u (D.diagEmb (centralUnit D a) * quatScalarAdelic D q.out)]
          rw [← mul_assoc g (D.diagEmb (centralUnit D a) * quatScalarAdelic D q.out) (quatScalarAdelic D u)]
          rw [← mul_assoc g (D.diagEmb (centralUnit D a)) (quatScalarAdelic D q.out)]
          have hcc : g * D.diagEmb (centralUnit D a) = D.diagEmb (centralUnit D a) * g :=
            (inv_mul_eq_iff_eq_mul.mp (by rw [← mul_assoc]; exact centralUnit_comm D a g)).symm
          rw [hcc, mul_assoc (D.diagEmb (centralUnit D a)) g (quatScalarAdelic D q.out)]
        rw [hc_eq, hmul_g, hf_D.2.1 _ hu,
          congrFun (indefQuatForms_central_principal hw_ge hw_wt hf_D a z (g * carayolQuatScalarUnit D q.out)) i]
        rfl
      have hR_span : (⟨R_op c f₀, Submodule.subset_span ⟨c, rfl⟩⟩ : W) =
          lam • ⟨R_op q.out f₀, Submodule.subset_span ⟨q.out, rfl⟩⟩ :=
        Subtype.ext hR_eq
      rw [hR_span]
      exact Submodule.smul_mem _ lam (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    exact ⟨S_span.map ⟨W.subtype, Subtype.val_injective⟩, by
      rw [Finset.coe_map]; change Submodule.span ℂ (W.subtype '' (S_span : Set W)) = W
      rw [← Submodule.map_span, htop, Submodule.map_top, Submodule.range_subtype]⟩
  let R_W (c : (New.𝔸f F)ˣ) : Module.End ℂ W :=
    { toFun := fun x ↦ ⟨R_op c x.1, by
        refine Submodule.span_induction (p := fun y _ ↦ R_op c y ∈ W)
          (fun y hy ↦ ?_) (by simp)
          (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by simpa [map_add] using W.add_mem ih₁ ih₂)
          (fun r y _ ih ↦ by simpa [map_smul] using W.smul_mem r ih) x.2
        rcases hy with ⟨c', rfl⟩
        exact Submodule.subset_span ⟨c' * c, Subtype.ext (by
          ext z g i; simp only [R_op, LinearMap.coe_mk, AddHom.coe_mk]
          rw [mul_assoc, ← map_mul, mul_comm c' c])⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hRW_comm : ∀ c₁ c₂, R_W c₁ ∘ₗ R_W c₂ = R_W c₂ ∘ₗ R_W c₁ := fun c₁ c₂ ↦
    LinearMap.ext fun x ↦ Subtype.ext (Subtype.ext (by
      ext z g i; simp only [LinearMap.coe_comp, Function.comp_apply, R_W, R_op, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [mul_assoc _ _ _, ← map_mul, mul_comm c₁ c₂, map_mul, ← mul_assoc]))
  obtain ⟨v_eig, hv_ne, hv_eig⟩ := exists_common_eigenvector_of_comm R_W hRW_comm
  let f_D' : IndefQuatFn D τ₀ w := v_eig.1.1
  have hf'_mem : f_D' ∈ IndefQuatForms D τ₀ hsplit w K := v_eig.1.2
  have hf'_ne : f_D' ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext (Subtype.ext h0))
  choose ω_fun hω_fun using hv_eig
  have hω_one : ω_fun 1 = 1 := by
    have h1 := congrArg (fun x : W ↦ x.1.1) (hω_fun 1)
    have h1' : f_D' = ω_fun 1 • f_D' := by simpa [R_W, R_op, f_D'] using h1
    exact smul_left_injective ℂ hf'_ne (by simpa using h1'.symm)
  have hω_mul (c₁ c₂ : (New.𝔸f F)ˣ) : ω_fun (c₁ * c₂) = ω_fun c₁ * ω_fun c₂ := by
    have h12 : R_W (c₁ * c₂) v_eig = R_W c₂ (R_W c₁ v_eig) := by
      apply Subtype.ext; apply Subtype.ext; ext z g i
      simp only [R_W, R_op, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_assoc _ _ _, ← map_mul, mul_comm c₁ c₂, map_mul, ← mul_assoc]
    have hl := congrArg (fun x : W ↦ x.1.1) (hω_fun (c₁ * c₂))
    have h_act : R_W (c₁ * c₂) v_eig = (ω_fun c₁ * ω_fun c₂) • v_eig := by
      rw [h12, hω_fun c₁, map_smul, hω_fun c₂, smul_smul, mul_comm (ω_fun c₁)]
    have hr := congrArg (fun x : W ↦ x.1.1) h_act
    exact smul_left_injective ℂ hf'_ne (hl.symm.trans hr)
  let ω : (New.𝔸f F)ˣ →* ℂˣ :=
    { toFun := fun c ↦
        ⟨ω_fun c, ω_fun c⁻¹, by rw [← hω_mul, mul_inv_cancel, hω_one],
          by rw [← hω_mul, inv_mul_cancel, hω_one]⟩
      map_one' := Units.ext hω_one
      map_mul' := fun c₁ c₂ ↦ Units.ext (hω_mul c₁ c₂) }
  have hω_act : ∀ (c : (New.𝔸f F)ˣ) z g,
      f_D' z (g * carayolQuatScalarUnit D c) = (ω c : ℂ) • f_D' z g := fun c z g ↦ by
    have h := congrFun (congrFun (congrArg (fun x : W ↦ x.1.1) (hω_fun c)) z) g
    simpa [R_W, R_op, f_D', ω] using h
  let ω_D := algHeckeChar_of_indefQuatCentralChar hw_ge hw_wt hKo hf'_mem hf'_ne ω hω_act
  have hW_heckeT (v : New.FinPlace F) (hv : D.IsSplitAtFinPlace v) (hvS : v ∉ S) :
      ∀ y ∈ W, indefQuatHeckeT D v (φ v hv) K y.1 = a_T v • y.1 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ indefQuatHeckeT D v (φ v hv) K y.1 = a_T v • y.1)
      (fun y hy ↦ ?_) (by simp [map_zero, smul_zero])
      (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by simp [map_add, ih₁, ih₂, smul_add])
      (fun r y _ ih ↦ by rw [Submodule.coe_smul_of_tower, map_smul, ih, smul_comm]) hy
    rcases hy with ⟨c, rfl⟩
    ext z g i
    have h1 := congrFun (congrFun (ha_T v hv hvS) z) (g * carayolQuatScalarUnit D c)
    change indefQuatHeckeT D v (φ v hv) K (fun z g ↦ f_D z (g * carayolQuatScalarUnit D c)) z g i =
      a_T v * f_D z (g * carayolQuatScalarUnit D c) i
    rw [scalarRightTranslate_heckeT (φ v hv) K (hK_max v hv hvS) f_D hf_D.2.1 c]; exact congrFun h1 i
  have hW_diagS (v : New.FinPlace F) (hv : D.IsSplitAtFinPlace v) (hvS : v ∉ S) :
      ∀ y ∈ W, ∀ z : UpperHalfPlane,
        quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (y.1 z) =
          a_S v • y.1 z := by
    intro y hy z
    refine Submodule.span_induction
      (p := fun y _ ↦ quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v)
        (New.uniformizer v)) (y.1 z) = a_S v • y.1 z)
      (fun y hy ↦ ?_) (by ext g i; simp [quatRightTranslate])
      (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by
        ext g i
        have hadd : quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
            (fun g ↦ (y₁.1 z g + y₂.1 z g)) g i =
            quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (y₁.1 z) g i +
            quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (y₂.1 z) g i := rfl
        change quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
          (fun g ↦ y₁.1 z g + y₂.1 z g) g i = a_S v * (y₁.1 z g i + y₂.1 z g i)
        rw [hadd, congrFun (congrFun ih₁ g) i, congrFun (congrFun ih₂ g) i]
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun r y _ ih ↦ by
        ext g i; rw [Submodule.coe_smul_of_tower]
        change r • (quatRightTranslate _ (y.1 z) g i) = _
        rw [congrFun (congrFun ih g) i]; simp only [Pi.smul_apply, smul_eq_mul]; ring) hy
    rcases hy with ⟨c, rfl⟩; ext g i
    have h1 := congrFun (ha_S v hv hvS z) (g * carayolQuatScalarUnit D c)
    change quatRightTranslate _ (fun g ↦ f_D z (g * carayolQuatScalarUnit D c)) g i =
      a_S v * f_D z (g * carayolQuatScalarUnit D c) i
    rw [scalarRightTranslate_diagS]; exact congrFun h1 i
  refine ⟨f_D', ω_D, hf'_mem, hf'_ne,
    fun v hv hvS ↦ hW_heckeT v hv hvS v_eig.1 v_eig.2,
    fun v hv hvS z ↦ hW_diagS v hv hvS v_eig.1 v_eig.2 z, hω_act,
    fun v hvS hv u hu ↦ omega_locIdele_eq_one_of_isMaximalCompactAt v (φ v hv) (hK_max v hv hvS)
      hf'_mem.2.1 hf'_ne hω_act u hu, fun v hv hvS ↦ ?_⟩
  obtain ⟨z₀, g₀, hz₀⟩ : ∃ z g, f_D' z g ≠ 0 := by
    by_contra h; push Not at h; exact hf'_ne (by ext z g i; exact congrFun (h z g) i)
  have h1 := congrFun (hW_diagS v hv hvS v_eig.1 v_eig.2 z₀) g₀
  have h3 : quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
      (f_D' z₀) g₀ = (ω_D.val.1 (New.locIdele v (New.uniformizer v)) : ℂ) • f_D' z₀ g₀ := by
    change f_D' z₀ (g₀ * D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) = _
    rw [diagAtPlace_same_eq_scalar']; exact hω_act (New.locIdele v (New.uniformizer v)) z₀ g₀
  exact smul_left_injective ℂ hz₀ (h3.symm.trans h1)

end CentralCharExtraction

end Lib.HilbertGalois.Carayol
