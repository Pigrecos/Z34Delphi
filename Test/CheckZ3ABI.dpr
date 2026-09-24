program CheckZ3ABI;
{$APPTYPE CONSOLE}
uses System.SysUtils, z3, z3_fpa;
procedure Check(Ok: Boolean; const MessageText: string);
begin if not Ok then raise Exception.Create(MessageText); end;
var Cfg:Z3_config; C:Z3_context; S:Z3_solver; G:Z3_goal;
 X,Y,A,V,B:Z3_ast; M:Z3_model; Sort:Z3_sort; N:UInt64;
 Major,Minor,Build,Revision:Cardinal; WithNames,WithoutNames:AnsiString;
begin
 try
  Z3_get_version(@Major,@Minor,@Build,@Revision);
  Writeln('Z3 ',Major,'.',Minor,'.',Build,'.',Revision);
  Check((Major=4) and (Minor=15) and (Build=3),'Unexpected DLL version');
  Check((SizeOf(Z3_decl_kind)=4) and (SizeOf(Z3_bool)=1) and (SizeOf(Z3_context)=SizeOf(Pointer)),'ABI sizes');
  Cfg:=Z3_mk_config; C:=Z3_mk_context(Cfg); Z3_del_config(Cfg);
  try
   Sort:=Z3_mk_bv_sort(C,64);
   X:=Z3_mk_const(C,Z3_mk_string_symbol(C,'x'),Sort);
   Y:=Z3_mk_const(C,Z3_mk_string_symbol(C,'y'),Sort);
   Check(Z3_get_decl_kind(C,Z3_get_app_decl(C,Z3_to_app(C,X)))=Z3_OP_UNINTERPRETED,'Uninterpreted enum');
   A:=Z3_mk_bvmul_no_overflow(C,X,Y,True);
   Check(Z3_get_decl_kind(C,Z3_get_app_decl(C,Z3_to_app(C,A)))=Z3_OP_BSMUL_NO_OVFL,'BVMUL enum');
   A:=Z3_mk_fpa_round_nearest_ties_to_even(C);
   Check(Z3_get_decl_kind(C,Z3_get_app_decl(C,Z3_to_app(C,A)))=Z3_OP_FPA_RM_NEAREST_TIES_TO_EVEN,'FPA enum');
   S:=Z3_mk_solver(C); Z3_solver_inc_ref(C,S);
   try
    Z3_solver_assert(C,S,Z3_mk_eq(C,X,Z3_mk_unsigned_int64(C,42,Sort)));
    Check(Z3_solver_check(C,S)=Z3_L_TRUE,'SAT');
    M:=Z3_solver_get_model(C,S); Z3_model_inc_ref(C,M);
    try
     Check(Z3_model_eval(C,M,X,True,@V),'model eval');
     Check(Z3_get_numeral_uint64(C,V,@N) and (N=42),'model numeral');
    finally Z3_model_dec_ref(C,M); end;
    Z3_solver_assert(C,S,Z3_mk_not(C,Z3_mk_eq(C,X,Z3_mk_unsigned_int64(C,42,Sort))));
    Check(Z3_solver_check(C,S)=Z3_L_FALSE,'UNSAT');
    Z3_solver_reset(C,S);
    B:=Z3_mk_const(C,Z3_mk_string_symbol(C,'flag'),Z3_mk_bool_sort(C));
    Z3_solver_assert(C,S,B);
    WithNames:=Z3_solver_to_dimacs_string(C,S,True);
    WithoutNames:=Z3_solver_to_dimacs_string(C,S,False);
    Check((Pos('flag',WithNames)>0) and (Pos('flag',WithoutNames)=0),'solver DIMACS boolean');
    G:=Z3_mk_goal(C,True,False,False); Z3_goal_inc_ref(C,G);
    try
     Z3_goal_assert(C,G,B);
     WithNames:=Z3_goal_to_dimacs_string(C,G,True);
     WithoutNames:=Z3_goal_to_dimacs_string(C,G,False);
     Check((Pos('flag',WithNames)>0) and (Pos('flag',WithoutNames)=0),'goal DIMACS boolean');
    finally Z3_goal_dec_ref(C,G); end;
   finally Z3_solver_dec_ref(C,S); end;
  finally Z3_del_context(C); end;
  Writeln('PASS: sizes, changed enums, SAT/UNSAT, model, both DIMACS bool parameters');
 except on E:Exception do begin Writeln(E.ClassName,': ',E.Message); Halt(1); end; end;
end.
