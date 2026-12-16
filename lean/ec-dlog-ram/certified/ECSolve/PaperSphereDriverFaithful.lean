import ECSolve.PaperSphereMachineCoverage
import ECSolve.PaperSphereDriverRun

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT Normalize
open scoped Columns.Bits

section
variable {K : Type} [Pack K] [FaithfulPack K] {d : ℕ}

local instance vectorFaithful : FaithfulPack (Vector K d) where
  inj := by
    intro x y h
    change encode (List.ofFn x.get) = encode (List.ofFn y.get) at h
    have he := List.ofFn_injective (encode_injective h)
    exact Vector.ext fun i hi => congrFun he ⟨i,hi⟩

local instance tableFaithful : FaithfulPack (Columns.Table K d) where
  inj := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    change encode (x,y) = encode (u,v) at h
    simpa only [encode_inj,Prod.mk.injEq,Columns.Table.mk.injEq] using h

local instance entryFaithful : FaithfulPack (Columns.Entry K) where
  inj := by
    rintro ⟨z,x,y⟩ ⟨w,u,v⟩ h
    change encode (z,x,y) = encode (w,u,v) at h
    simpa only [encode_inj,Prod.mk.injEq,Columns.Entry.mk.injEq] using h

variable [Field K]
local instance unitsFaithful : FaithfulPack Kˣ where
  inj := fun x y h => Units.ext (encode_injective (show encode x.val = encode y.val from h))

local instance payloadFaithful : FaithfulPack (Columns.Payload K d) where
  inj := by
    rintro ⟨s,z,x,y⟩ ⟨t,w,u,v⟩ h
    change encode (s,z,x,y) = encode (t,w,u,v) at h
    simpa only [encode_inj,Prod.mk.injEq,Columns.Payload.mk.injEq] using h

omit [Pack K] [FaithfulPack K] in
theorem chart_injective : Function.Injective (Normalize.Bits.data (L := K)) := by
  rintro ⟨a,b,c,d,e,_,_,_,_⟩ ⟨f,g,h,i,j,_,_,_,_⟩ he
  simpa only [Normalize.Bits.data,Prod.mk.injEq,Chart.Input.mk.injEq] using he

variable (D : CurveInput)
theorem representation_injective : Function.Injective (representation D) := by
  rintro (x | ⟨a,m,C,u,v⟩) (y | ⟨b,n,E,z,t⟩) he
  · simp only [representation,encode_inj,Prod.mk.injEq] at he
    exact congrArg Sum.inl he.2
  · have ht := encode_injective (show encode false = encode true from (Tree.pair.inj he).1)
    contradiction
  · have ht := encode_injective (show encode true = encode false from (Tree.pair.inj he).1)
    contradiction
  · simp only [representation,encode_inj,Prod.mk.injEq] at he
    obtain ⟨_,rfl,rfl,he,rfl,rfl⟩ := he
    rw [chart_injective he]

/-- The header determines a unique typed input to the RAM driver,
including the chart and both payloads in the long-order case. -/
theorem header_front (x : Front D)
    (hx : representation D x = (header D).2.2.2) : x = front D :=
  representation_injective D hx
end
end ECSolve.FineDigits.Sphere.DriverSetup
