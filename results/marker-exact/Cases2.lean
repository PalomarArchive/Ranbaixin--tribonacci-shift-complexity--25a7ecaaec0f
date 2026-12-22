module
public import Rows
public import Vertices
public import Systems

@[expose] public section
namespace MarkerExact.Cases2
open Data Bitmap

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def b0 : Block := [v69]
def b1 : Block := [v42,v53,v59,v61]
def b2 : Block := [v25]
def b3 : Block := [v19]
def b4 : Block := [v29,v63,v65,v67,v68]
def b5 : Block := [v31]
def b6 : Block := [v11,v12,v13,v14,v17,v22,v24,v32,v33,v36,v37,v38,v40,v41,v42,v45,v46,v47,v48,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61]
def b7 : Block := [v21]
def b8 : Block := [v8]
def b9 : Block := [v7]
def b10 : Block := [v16]
def b11 : Block := [v23]
def b12 : Block := [v20]
def b13 : Block := [v5]
def b14 : Block := [v18]
def b15 : Block := [v4]
def b16 : Block := [v1]
def b17 : Block := [v6,v10,v12,v14,v17,v24,v33,v35,v37,v38,v39,v41,v44,v46,v48,v49,v51,v52,v55,v57,v58,v60]
def b18 : Block := [v3]
def b19 : Block := [v15]
def b20 : Block := [v28,v29,v62,v63,v64,v65,v66,v67,v68]
def b21 : Block := [v30]
def b22 : Block := [v27]
def b23 : Block := [v26]
def b24 : Block := [v2,v6,v9,v10,v11,v12,v13,v14,v17,v22,v24,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61]
def b25 : Block := [v23,v25]
def b26 : Block := [v18,v19]
def b27 : Block := [v3,v7]
def b28 : Block := [v15,v16]
def b29 : Block := [v0]
def b30 : Block := [v2,v6,v9,v10,v11,v12,v13,v14,v17,v22,v24,v32,v33,v34,v35,v36,v37,v38,v39,v41,v43,v44,v45,v46,v47,v48,v49,v51,v52,v54,v55,v56,v57,v58,v60]
def b31 : Block := [v0,v26]
def b32 : Block := [v8,v11,v12,v13,v14,v17,v19,v21,v22,v24,v25,v32,v33,v36,v37,v38,v40,v41,v42,v45,v46,v47,v48,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61]
def b33 : Block := [v7,v16]
def b34 : Block := [v20,v23]
def b35 : Block := [v5,v7]
def b36 : Block := [v4,v18]
def b37 : Block := [v1,v16]
def b38 : Block := [v6,v8,v10,v12,v14,v17,v18,v21,v23,v24,v33,v35,v37,v38,v39,v41,v44,v46,v48,v49,v51,v52,v55,v57,v58,v60]
def b39 : Block := [v3,v15,v26,v27,v28,v29,v30,v31,v62,v63,v64,v65,v66,v67,v68]
def b40 : Block := [v29,v31,v63,v65,v67,v68]
def b41 : Block := [v2,v4,v6,v8,v9,v10,v11,v12,v13,v14,v17,v18,v19,v20,v21,v22,v23,v24,v25,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61]
def b42 : Block := [v0,v1,v3,v5,v7,v15,v16]
def b43 : Block := [v20,v21]
def b44 : Block := [v0,v1]
def b45 : Block := [v4,v8]
def b46 : Block := [v0,v5]
def b47 : Block := [v0,v3,v5,v7]
def b48 : Block := [v0,v1,v15,v16]
def b49 : Block := [v0,v3]
def b50 : Block := [v0,v15]
def b51 : Block := [v2,v4,v6,v8,v9,v10,v11,v12,v13,v14,v17,v18,v20,v21,v22,v23,v24,v32,v33,v34,v35,v36,v37,v38,v39,v41,v43,v44,v45,v46,v47,v48,v49,v51,v52,v54,v55,v56,v57,v58,v60]
def b52 : Block := [v0,v1,v3,v5,v15]
def b53 : Block := [v28,v29,v30,v31,v62,v63,v64,v65,v66,v67,v68]
def b54 : Block := [v0,v1,v5,v26,v27]
def b55 : Block := [v26,v27]
def b56 : Block := [v4,v20]
def b57 : Block := [v26,v30]
def b58 : Block := [v1,v5,v26,v27]
def b59 : Block := [v0,v1,v5]

def states : List Block := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31]

theorem head : states[0]?.getD [] = [initial] := by decide +kernel

private theorem row0 : rowOK edges2 states b0 [(1,1),(2,1),(3,1),(4,1),(5,1)] := by
  decide +kernel
private def end0 : Ending := [(b1,[b32,b33]),(b2,[b34,b35]),(b3,[b36,b37]),(b40,[b38,b39])]
private theorem tail0 : lastOK edges2 2 b0 8 end0 := by
  decide +kernel

private theorem row1 : rowOK edges2 states b1 [(2,1),(3,1),(6,1),(7,1),(8,1),(9,1),(10,1)] := by
  decide +kernel
private def end1 : Ending := [(b6,[b41,b42]),(b2,[b34,b35]),(b7,[b43,b44]),(b3,[b36,b37]),(b8,[b45,b46]),(b9,[b47]),(b10,[b48])]
private theorem tail1 : lastOK edges2 2 b1 12 end1 := by
  decide +kernel

private theorem row2 : rowOK edges2 states b2 [(9,1),(11,1),(12,1),(13,1)] := by
  decide +kernel
private def end2 : Ending := [(b11,[b34,b49]),(b12,[b12,b29]),(b9,[b47]),(b13,[b46])]
private theorem tail2 : lastOK edges2 2 b2 6 end2 := by
  decide +kernel

private theorem row3 : rowOK edges2 states b3 [(10,1),(14,1),(15,1),(16,1)] := by
  decide +kernel
private def end3 : Ending := [(b14,[b36,b50]),(b15,[b15,b29]),(b10,[b48]),(b16,[b44])]
private theorem tail3 : lastOK edges2 2 b3 6 end3 := by
  decide +kernel

private theorem row4 : rowOK edges2 states b4 [(5,1),(11,1),(14,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1)] := by
  decide +kernel
private def end4 : Ending := [(b17,[b51,b52]),(b11,[b34,b49]),(b14,[b36,b50]),(b18,[b49]),(b19,[b50]),(b53,[b51,b39]),(b55,[b54])]
private theorem tail4 : lastOK edges2 2 b4 11 end4 := by
  decide +kernel

private theorem row5 : rowOK edges2 states b5 [(7,1),(8,1),(21,1),(22,1)] := by
  decide +kernel
private def end5 : Ending := [(b7,[b43,b44]),(b8,[b45,b46]),(b21,[b56,b57]),(b22,[b58])]
private theorem tail5 : lastOK edges2 2 b5 7 end5 := by
  decide +kernel

private theorem row6 : rowOK edges2 states b6 [(7,1),(8,1),(12,1),(13,1),(15,1),(16,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1)] := by
  decide +kernel
private def end6 : Ending := [(b24,[b41,b42]),(b25,[b34,b47]),(b43,[b43,b44]),(b26,[b36,b48]),(b45,[b45,b46]),(b27,[b47]),(b28,[b48]),(b59,[b59])]
private theorem tail6 : lastOK edges2 2 b6 13 end6 := by
  decide +kernel

private theorem row7 : rowOK edges2 states b7 [(7,1),(12,1),(16,1),(29,1)] := by
  decide +kernel
private def end7 : Ending := [(b43,[b43,b44]),(b44,[b44])]
private theorem tail7 : lastOK edges2 2 b7 3 end7 := by
  decide +kernel

private theorem row8 : rowOK edges2 states b8 [(8,1),(13,1),(15,1),(29,1)] := by
  decide +kernel
private def end8 : Ending := [(b45,[b45,b46]),(b46,[b46])]
private theorem tail8 : lastOK edges2 2 b8 3 end8 := by
  decide +kernel

private theorem row9 : rowOK edges2 states b9 [(13,1),(27,1),(29,1)] := by
  decide +kernel
private def end9 : Ending := [(b27,[b47]),(b46,[b46])]
private theorem tail9 : lastOK edges2 2 b9 2 end9 := by
  decide +kernel

private theorem row10 : rowOK edges2 states b10 [(16,1),(28,1),(29,1)] := by
  decide +kernel
private def end10 : Ending := [(b28,[b48]),(b44,[b44])]
private theorem tail10 : lastOK edges2 2 b10 2 end10 := by
  decide +kernel

private theorem row11 : rowOK edges2 states b11 [(11,1),(12,1),(18,1),(29,1)] := by
  decide +kernel
private def end11 : Ending := [(b11,[b34,b49]),(b12,[b12,b29]),(b18,[b49]),(b29,[b29])]
private theorem tail11 : lastOK edges2 2 b11 6 end11 := by
  decide +kernel

private theorem row12 : rowOK edges2 states b12 [(12,1),(29,1)] := by
  decide +kernel
private def end12 : Ending := [(b12,[b12,b29]),(b29,[b29])]
private theorem tail12 : lastOK edges2 2 b12 3 end12 := by
  decide +kernel

private theorem row13 : rowOK edges2 states b13 [(13,1),(29,1)] := by
  decide +kernel
private def end13 : Ending := [(b46,[b46])]
private theorem tail13 : lastOK edges2 2 b13 1 end13 := by
  decide +kernel

private theorem row14 : rowOK edges2 states b14 [(14,1),(15,1),(19,1),(29,1)] := by
  decide +kernel
private def end14 : Ending := [(b14,[b36,b50]),(b15,[b15,b29]),(b19,[b50]),(b29,[b29])]
private theorem tail14 : lastOK edges2 2 b14 6 end14 := by
  decide +kernel

private theorem row15 : rowOK edges2 states b15 [(15,1),(29,1)] := by
  decide +kernel
private def end15 : Ending := [(b15,[b15,b29]),(b29,[b29])]
private theorem tail15 : lastOK edges2 2 b15 3 end15 := by
  decide +kernel

private theorem row16 : rowOK edges2 states b16 [(16,1),(29,1)] := by
  decide +kernel
private def end16 : Ending := [(b44,[b44])]
private theorem tail16 : lastOK edges2 2 b16 1 end16 := by
  decide +kernel

private theorem row17 : rowOK edges2 states b17 [(7,1),(8,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(18,1),(19,1),(29,1),(30,1)] := by
  decide +kernel
private def end17 : Ending := [(b30,[b51,b52]),(b11,[b34,b49]),(b43,[b43,b44]),(b14,[b36,b50]),(b45,[b45,b46]),(b18,[b49]),(b19,[b50]),(b59,[b59])]
private theorem tail17 : lastOK edges2 2 b17 13 end17 := by
  decide +kernel

private theorem row18 : rowOK edges2 states b18 [(18,1),(29,1)] := by
  decide +kernel
private def end18 : Ending := [(b18,[b49]),(b29,[b29])]
private theorem tail18 : lastOK edges2 2 b18 2 end18 := by
  decide +kernel

private theorem row19 : rowOK edges2 states b19 [(19,1),(29,1)] := by
  decide +kernel
private def end19 : Ending := [(b19,[b50]),(b29,[b29])]
private theorem tail19 : lastOK edges2 2 b19 2 end19 := by
  decide +kernel

private theorem row20 : rowOK edges2 states b20 [(5,1),(11,1),(14,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(30,1)] := by
  decide +kernel
private def end20 : Ending := [(b30,[b51,b52]),(b11,[b34,b49]),(b14,[b36,b50]),(b18,[b49]),(b19,[b50]),(b53,[b51,b39]),(b55,[b54])]
private theorem tail20 : lastOK edges2 2 b20 11 end20 := by
  decide +kernel

private theorem row21 : rowOK edges2 states b21 [(12,1),(15,1),(21,1),(23,1)] := by
  decide +kernel
private def end21 : Ending := [(b12,[b12,b29]),(b15,[b15,b29]),(b21,[b56,b57]),(b23,[b31])]
private theorem tail21 : lastOK edges2 2 b21 7 end21 := by
  decide +kernel

private theorem row22 : rowOK edges2 states b22 [(13,1),(16,1),(22,1),(23,1)] := by
  decide +kernel
private def end22 : Ending := [(b58,[b54])]
private theorem tail22 : lastOK edges2 2 b22 1 end22 := by
  decide +kernel

private theorem row23 : rowOK edges2 states b23 [(31,1)] := by
  decide +kernel
private def end23 : Ending := [(b31,[b31])]
private theorem tail23 : lastOK edges2 2 b23 1 end23 := by
  decide +kernel

private theorem row24 : rowOK edges2 states b24 [(7,1),(8,1),(12,1),(13,1),(15,1),(16,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1)] := by
  decide +kernel
private def end24 : Ending := [(b24,[b41,b42]),(b25,[b34,b47]),(b43,[b43,b44]),(b26,[b36,b48]),(b45,[b45,b46]),(b27,[b47]),(b28,[b48]),(b59,[b59])]
private theorem tail24 : lastOK edges2 2 b24 13 end24 := by
  decide +kernel

private theorem row25 : rowOK edges2 states b25 [(11,1),(12,1),(13,1),(27,1),(29,1)] := by
  decide +kernel
private def end25 : Ending := [(b11,[b34,b49]),(b12,[b12,b29]),(b27,[b47]),(b46,[b46])]
private theorem tail25 : lastOK edges2 2 b25 6 end25 := by
  decide +kernel

private theorem row26 : rowOK edges2 states b26 [(14,1),(15,1),(16,1),(28,1),(29,1)] := by
  decide +kernel
private def end26 : Ending := [(b14,[b36,b50]),(b15,[b15,b29]),(b28,[b48]),(b44,[b44])]
private theorem tail26 : lastOK edges2 2 b26 6 end26 := by
  decide +kernel

private theorem row27 : rowOK edges2 states b27 [(13,1),(27,1),(29,1)] := by
  decide +kernel
private def end27 : Ending := [(b27,[b47]),(b46,[b46])]
private theorem tail27 : lastOK edges2 2 b27 2 end27 := by
  decide +kernel

private theorem row28 : rowOK edges2 states b28 [(16,1),(28,1),(29,1)] := by
  decide +kernel
private def end28 : Ending := [(b28,[b48]),(b44,[b44])]
private theorem tail28 : lastOK edges2 2 b28 2 end28 := by
  decide +kernel

private theorem row29 : rowOK edges2 states b29 [(29,1)] := by
  decide +kernel
private def end29 : Ending := [(b29,[b29])]
private theorem tail29 : lastOK edges2 2 b29 1 end29 := by
  decide +kernel

private theorem row30 : rowOK edges2 states b30 [(7,1),(8,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(18,1),(19,1),(29,1),(30,1)] := by
  decide +kernel
private def end30 : Ending := [(b30,[b51,b52]),(b11,[b34,b49]),(b43,[b43,b44]),(b14,[b36,b50]),(b45,[b45,b46]),(b18,[b49]),(b19,[b50]),(b59,[b59])]
private theorem tail30 : lastOK edges2 2 b30 13 end30 := by
  decide +kernel

private theorem row31 : rowOK edges2 states b31 [(31,1)] := by
  decide +kernel
private def end31 : Ending := [(b31,[b31])]
private theorem tail31 : lastOK edges2 2 b31 1 end31 := by
  decide +kernel

theorem regular : RowsOK edges2 states Base2.rows :=
  List.Forall₂.cons row0 (
  List.Forall₂.cons row1 (
  List.Forall₂.cons row2 (
  List.Forall₂.cons row3 (
  List.Forall₂.cons row4 (
  List.Forall₂.cons row5 (
  List.Forall₂.cons row6 (
  List.Forall₂.cons row7 (
  List.Forall₂.cons row8 (
  List.Forall₂.cons row9 (
  List.Forall₂.cons row10 (
  List.Forall₂.cons row11 (
  List.Forall₂.cons row12 (
  List.Forall₂.cons row13 (
  List.Forall₂.cons row14 (
  List.Forall₂.cons row15 (
  List.Forall₂.cons row16 (
  List.Forall₂.cons row17 (
  List.Forall₂.cons row18 (
  List.Forall₂.cons row19 (
  List.Forall₂.cons row20 (
  List.Forall₂.cons row21 (
  List.Forall₂.cons row22 (
  List.Forall₂.cons row23 (
  List.Forall₂.cons row24 (
  List.Forall₂.cons row25 (
  List.Forall₂.cons row26 (
  List.Forall₂.cons row27 (
  List.Forall₂.cons row28 (
  List.Forall₂.cons row29 (
  List.Forall₂.cons row30 (
  List.Forall₂.cons row31 (
  List.Forall₂.nil))))))))))))))))))))))))))))))))

theorem final : TailsOK edges2 2 states Base2.beta :=
  List.Forall₂.cons ⟨end0,tail0⟩ (
  List.Forall₂.cons ⟨end1,tail1⟩ (
  List.Forall₂.cons ⟨end2,tail2⟩ (
  List.Forall₂.cons ⟨end3,tail3⟩ (
  List.Forall₂.cons ⟨end4,tail4⟩ (
  List.Forall₂.cons ⟨end5,tail5⟩ (
  List.Forall₂.cons ⟨end6,tail6⟩ (
  List.Forall₂.cons ⟨end7,tail7⟩ (
  List.Forall₂.cons ⟨end8,tail8⟩ (
  List.Forall₂.cons ⟨end9,tail9⟩ (
  List.Forall₂.cons ⟨end10,tail10⟩ (
  List.Forall₂.cons ⟨end11,tail11⟩ (
  List.Forall₂.cons ⟨end12,tail12⟩ (
  List.Forall₂.cons ⟨end13,tail13⟩ (
  List.Forall₂.cons ⟨end14,tail14⟩ (
  List.Forall₂.cons ⟨end15,tail15⟩ (
  List.Forall₂.cons ⟨end16,tail16⟩ (
  List.Forall₂.cons ⟨end17,tail17⟩ (
  List.Forall₂.cons ⟨end18,tail18⟩ (
  List.Forall₂.cons ⟨end19,tail19⟩ (
  List.Forall₂.cons ⟨end20,tail20⟩ (
  List.Forall₂.cons ⟨end21,tail21⟩ (
  List.Forall₂.cons ⟨end22,tail22⟩ (
  List.Forall₂.cons ⟨end23,tail23⟩ (
  List.Forall₂.cons ⟨end24,tail24⟩ (
  List.Forall₂.cons ⟨end25,tail25⟩ (
  List.Forall₂.cons ⟨end26,tail26⟩ (
  List.Forall₂.cons ⟨end27,tail27⟩ (
  List.Forall₂.cons ⟨end28,tail28⟩ (
  List.Forall₂.cons ⟨end29,tail29⟩ (
  List.Forall₂.cons ⟨end30,tail30⟩ (
  List.Forall₂.cons ⟨end31,tail31⟩ (
  List.Forall₂.nil))))))))))))))))))))))))))))))))

end MarkerExact.Cases2
