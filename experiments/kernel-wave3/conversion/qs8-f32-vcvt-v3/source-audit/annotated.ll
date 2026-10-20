; ModuleID = 'unit.c'
source_filename = "unit.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.int8x8_t = type { [8 x i8] }
%struct.int16x8_t = type { [8 x i16] }
%struct.int16x4_t = type { [4 x i16] }
%struct.float32x2_t = type { [2 x float] }
%struct.float32x4_t = type { [4 x float] }
%struct.int32x4_t = type { [4 x i32] }
%struct.vint8m2_t = type { [32 x i8] }
%struct.vint16m4_t = type { [32 x i16] }
%struct.vfloat32m8_t = type { [32 x float] }
%struct.vint32m8_t = type { [32 x i32] }
%struct.xnn_qs8_f32_cvt_params = type { %struct.anon }
%struct.anon = type { i32, float }

@.str = private unnamed_addr constant [11 x i8] c"batch != 0\00", align 1
@.str.1 = private unnamed_addr constant [9 x i8] c"./neon.c\00", align 1
@__PRETTY_FUNCTION__.test_neon = private unnamed_addr constant [95 x i8] c"void test_neon(size_t, const int8_t *, float *, const struct xnn_qs8_f32_cvt_params *restrict)\00", align 1
@.str.2 = private unnamed_addr constant [28 x i8] c"batch % sizeof(int8_t) == 0\00", align 1
@.str.3 = private unnamed_addr constant [14 x i8] c"input != NULL\00", align 1
@.str.4 = private unnamed_addr constant [15 x i8] c"output != NULL\00", align 1
@.str.5 = private unnamed_addr constant [28 x i8] c"batch >= 1 * sizeof(int8_t)\00", align 1
@.str.6 = private unnamed_addr constant [28 x i8] c"batch <= 7 * sizeof(int8_t)\00", align 1
@.str.7 = private unnamed_addr constant [8 x i8] c"./rvv.c\00", align 1
@__PRETTY_FUNCTION__.test_rvv = private unnamed_addr constant [94 x i8] c"void test_rvv(size_t, const int8_t *, float *, const struct xnn_qs8_f32_cvt_params *restrict)\00", align 1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local signext i16 @wrap16(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  %3 = alloca i16, align 2
  store i64 %0, i64* %2, align 8
  %4 = load i64, i64* %2, align 8
  %5 = trunc i64 %4 to i16
  store i16 %5, i16* %3, align 2
  %6 = load i16, i16* %3, align 2
  %7 = zext i16 %6 to i32
  %8 = icmp sle i32 %7, 32767
  br i1 %8, label %9, label %12

9:                                                ; preds = %1
  %10 = load i16, i16* %3, align 2
  %11 = sext i16 %10 to i32
  br label %20

12:                                               ; preds = %1
  %13 = load i16, i16* %3, align 2
  %14 = zext i16 %13 to i32
  %15 = sub nsw i32 65535, %14
  %16 = sext i32 %15 to i64
  %17 = sub nsw i64 -1, %16
  %18 = trunc i64 %17 to i16
  %19 = sext i16 %18 to i32
  br label %20

20:                                               ; preds = %12, %9
  %21 = phi i32 [ %11, %9 ], [ %19, %12 ]
  %22 = trunc i32 %21 to i16
  ret i16 %22
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @vld1_s8(i8* noundef %0) #0 {
  %2 = alloca %struct.int8x8_t, align 1
  %3 = alloca i8*, align 8
  %4 = alloca i64, align 8
  store i8* %0, i8** %3, align 8
  %5 = bitcast %struct.int8x8_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 1 %5, i8 0, i64 8, i1 false)
  store i64 0, i64* %4, align 8
  br label %6

6:                                                ; preds = %17, %1
  %7 = load i64, i64* %4, align 8
  %8 = icmp ult i64 %7, 8
  br i1 %8, label %9, label %20

9:                                                ; preds = %6
  %10 = load i8*, i8** %3, align 8
  %11 = load i64, i64* %4, align 8
  %12 = getelementptr inbounds i8, i8* %10, i64 %11
  %13 = load i8, i8* %12, align 1
  %14 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %2, i32 0, i32 0
  %15 = load i64, i64* %4, align 8
  %16 = getelementptr inbounds [8 x i8], [8 x i8]* %14, i64 0, i64 %15
  store i8 %13, i8* %16, align 1
  br label %17

17:                                               ; preds = %9
  %18 = load i64, i64* %4, align 8
  %19 = add i64 %18, 1
  store i64 %19, i64* %4, align 8
  br label %6, !llvm.loop !5

20:                                               ; preds = %6
  %21 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %2, i32 0, i32 0
  %22 = bitcast [8 x i8]* %21 to i64*
  %23 = load i64, i64* %22, align 1
  ret i64 %23
}

; Function Attrs: argmemonly nofree nounwind willreturn writeonly
declare void @llvm.memset.p0i8.i64(i8* nocapture writeonly, i8, i64, i1 immarg) #1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vdupq_n_s16(i16 noundef signext %0) #0 {
  %2 = alloca %struct.int16x8_t, align 2
  %3 = alloca i16, align 2
  %4 = alloca i64, align 8
  store i16 %0, i16* %3, align 2
  %5 = bitcast %struct.int16x8_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %5, i8 0, i64 16, i1 false)
  store i64 0, i64* %4, align 8
  br label %6

6:                                                ; preds = %14, %1
  %7 = load i64, i64* %4, align 8
  %8 = icmp ult i64 %7, 8
  br i1 %8, label %9, label %17

9:                                                ; preds = %6
  %10 = load i16, i16* %3, align 2
  %11 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %2, i32 0, i32 0
  %12 = load i64, i64* %4, align 8
  %13 = getelementptr inbounds [8 x i16], [8 x i16]* %11, i64 0, i64 %12
  store i16 %10, i16* %13, align 2
  br label %14

14:                                               ; preds = %9
  %15 = load i64, i64* %4, align 8
  %16 = add i64 %15, 1
  store i64 %16, i64* %4, align 8
  br label %6, !llvm.loop !7

17:                                               ; preds = %6
  %18 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %2, i32 0, i32 0
  %19 = bitcast [8 x i16]* %18 to { i64, i64 }*
  %20 = load { i64, i64 }, { i64, i64 }* %19, align 2
  ret { i64, i64 } %20
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @vget_low_s16(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.int16x4_t, align 2
  %4 = alloca %struct.int16x8_t, align 2
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int16x8_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 2
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 2
  %9 = bitcast %struct.int16x4_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %21, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %24

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = getelementptr inbounds [8 x i16], [8 x i16]* %14, i64 0, i64 %15
  %17 = load i16, i16* %16, align 2
  %18 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %19 = load i64, i64* %5, align 8
  %20 = getelementptr inbounds [4 x i16], [4 x i16]* %18, i64 0, i64 %19
  store i16 %17, i16* %20, align 2
  br label %21

21:                                               ; preds = %13
  %22 = load i64, i64* %5, align 8
  %23 = add i64 %22, 1
  store i64 %23, i64* %5, align 8
  br label %10, !llvm.loop !8

24:                                               ; preds = %10
  %25 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %26 = bitcast [4 x i16]* %25 to i64*
  %27 = load i64, i64* %26, align 2
  ret i64 %27
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @vget_high_s16(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.int16x4_t, align 2
  %4 = alloca %struct.int16x8_t, align 2
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int16x8_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 2
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 2
  %9 = bitcast %struct.int16x4_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %22, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %25

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = add i64 %15, 4
  %17 = getelementptr inbounds [8 x i16], [8 x i16]* %14, i64 0, i64 %16
  %18 = load i16, i16* %17, align 2
  %19 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %20 = load i64, i64* %5, align 8
  %21 = getelementptr inbounds [4 x i16], [4 x i16]* %19, i64 0, i64 %20
  store i16 %18, i16* %21, align 2
  br label %22

22:                                               ; preds = %13
  %23 = load i64, i64* %5, align 8
  %24 = add i64 %23, 1
  store i64 %24, i64* %5, align 8
  br label %10, !llvm.loop !9

25:                                               ; preds = %10
  %26 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %27 = bitcast [4 x i16]* %26 to i64*
  %28 = load i64, i64* %27, align 2
  ret i64 %28
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @vst1_f32(float* noundef %0, <2 x float> %1) #2 {
  %3 = alloca %struct.float32x2_t, align 4
  %4 = alloca float*, align 8
  %5 = alloca i64, align 8
  %6 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %7 = bitcast [2 x float]* %6 to <2 x float>*
  store <2 x float> %1, <2 x float>* %7, align 4
  store float* %0, float** %4, align 8
  store i64 0, i64* %5, align 8
  br label %8

8:                                                ; preds = %19, %2
  %9 = load i64, i64* %5, align 8
  %10 = icmp ult i64 %9, 2
  br i1 %10, label %11, label %22

11:                                               ; preds = %8
  %12 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [2 x float], [2 x float]* %12, i64 0, i64 %13
  %15 = load float, float* %14, align 4
  %16 = load float*, float** %4, align 8
  %17 = load i64, i64* %5, align 8
  %18 = getelementptr inbounds float, float* %16, i64 %17
  store float %15, float* %18, align 4
  br label %19

19:                                               ; preds = %11
  %20 = load i64, i64* %5, align 8
  %21 = add i64 %20, 1
  store i64 %21, i64* %5, align 8
  br label %8, !llvm.loop !10

22:                                               ; preds = %8
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @vst1_lane_f32(float* noundef %0, <2 x float> %1, i32 noundef %2) #2 {
  %4 = alloca %struct.float32x2_t, align 4
  %5 = alloca float*, align 8
  %6 = alloca i32, align 4
  %7 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %4, i32 0, i32 0
  %8 = bitcast [2 x float]* %7 to <2 x float>*
  store <2 x float> %1, <2 x float>* %8, align 4
  store float* %0, float** %5, align 8
  store i32 %2, i32* %6, align 4
  %9 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %4, i32 0, i32 0
  %10 = load i32, i32* %6, align 4
  %11 = sext i32 %10 to i64
  %12 = getelementptr inbounds [2 x float], [2 x float]* %9, i64 0, i64 %11
  %13 = load float, float* %12, align 4
  %14 = load float*, float** %5, align 8
  store float %13, float* %14, align 4
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { <2 x float>, <2 x float> } @vdupq_n_f32(float noundef %0) #0 {
  %2 = alloca %struct.float32x4_t, align 4
  %3 = alloca float, align 4
  %4 = alloca i64, align 8
  store float %0, float* %3, align 4
  %5 = bitcast %struct.float32x4_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %5, i8 0, i64 16, i1 false)
  store i64 0, i64* %4, align 8
  br label %6

6:                                                ; preds = %14, %1
  %7 = load i64, i64* %4, align 8
  %8 = icmp ult i64 %7, 4
  br i1 %8, label %9, label %17

9:                                                ; preds = %6
  %10 = load float, float* %3, align 4
  %11 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %2, i32 0, i32 0
  %12 = load i64, i64* %4, align 8
  %13 = getelementptr inbounds [4 x float], [4 x float]* %11, i64 0, i64 %12
  store float %10, float* %13, align 4
  br label %14

14:                                               ; preds = %9
  %15 = load i64, i64* %4, align 8
  %16 = add i64 %15, 1
  store i64 %16, i64* %4, align 8
  br label %6, !llvm.loop !11

17:                                               ; preds = %6
  %18 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %2, i32 0, i32 0
  %19 = bitcast [4 x float]* %18 to { <2 x float>, <2 x float> }*
  %20 = load { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %19, align 4
  ret { <2 x float>, <2 x float> } %20
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @vst1q_f32(float* noundef %0, <2 x float> %1, <2 x float> %2) #2 {
  %4 = alloca %struct.float32x4_t, align 4
  %5 = alloca float*, align 8
  %6 = alloca i64, align 8
  %7 = bitcast %struct.float32x4_t* %4 to { <2 x float>, <2 x float> }*
  %8 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %7, i32 0, i32 0
  store <2 x float> %1, <2 x float>* %8, align 4
  %9 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %7, i32 0, i32 1
  store <2 x float> %2, <2 x float>* %9, align 4
  store float* %0, float** %5, align 8
  store i64 0, i64* %6, align 8
  br label %10

10:                                               ; preds = %21, %3
  %11 = load i64, i64* %6, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %24

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %6, align 8
  %16 = getelementptr inbounds [4 x float], [4 x float]* %14, i64 0, i64 %15
  %17 = load float, float* %16, align 4
  %18 = load float*, float** %5, align 8
  %19 = load i64, i64* %6, align 8
  %20 = getelementptr inbounds float, float* %18, i64 %19
  store float %17, float* %20, align 4
  br label %21

21:                                               ; preds = %13
  %22 = load i64, i64* %6, align 8
  %23 = add i64 %22, 1
  store i64 %23, i64* %6, align 8
  br label %10, !llvm.loop !12

24:                                               ; preds = %10
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %0, <2 x float> %1, <2 x float> %2, <2 x float> %3) #2 {
  %5 = alloca %struct.float32x4_t, align 4
  %6 = alloca %struct.float32x4_t, align 4
  %7 = alloca %struct.float32x4_t, align 4
  %8 = alloca i64, align 8
  %9 = bitcast %struct.float32x4_t* %6 to { <2 x float>, <2 x float> }*
  %10 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %9, i32 0, i32 0
  store <2 x float> %0, <2 x float>* %10, align 4
  %11 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %9, i32 0, i32 1
  store <2 x float> %1, <2 x float>* %11, align 4
  %12 = bitcast %struct.float32x4_t* %7 to { <2 x float>, <2 x float> }*
  %13 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %12, i32 0, i32 0
  store <2 x float> %2, <2 x float>* %13, align 4
  %14 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %12, i32 0, i32 1
  store <2 x float> %3, <2 x float>* %14, align 4
  %15 = bitcast %struct.float32x4_t* %5 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %15, i8 0, i64 16, i1 false)
  store i64 0, i64* %8, align 8
  br label %16

16:                                               ; preds = %32, %4
  %17 = load i64, i64* %8, align 8
  %18 = icmp ult i64 %17, 4
  br i1 %18, label %19, label %35

19:                                               ; preds = %16
  %20 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %6, i32 0, i32 0
  %21 = load i64, i64* %8, align 8
  %22 = getelementptr inbounds [4 x float], [4 x float]* %20, i64 0, i64 %21
  %23 = load float, float* %22, align 4
  %24 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %7, i32 0, i32 0
  %25 = load i64, i64* %8, align 8
  %26 = getelementptr inbounds [4 x float], [4 x float]* %24, i64 0, i64 %25
  %27 = load float, float* %26, align 4
  %28 = fmul float %23, %27
  %29 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %5, i32 0, i32 0
  %30 = load i64, i64* %8, align 8
  %31 = getelementptr inbounds [4 x float], [4 x float]* %29, i64 0, i64 %30
  store float %28, float* %31, align 4
  br label %32

32:                                               ; preds = %19
  %33 = load i64, i64* %8, align 8
  %34 = add i64 %33, 1
  store i64 %34, i64* %8, align 8
  br label %16, !llvm.loop !13

35:                                               ; preds = %16
  %36 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %5, i32 0, i32 0
  %37 = bitcast [4 x float]* %36 to { <2 x float>, <2 x float> }*
  %38 = load { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %37, align 4
  ret { <2 x float>, <2 x float> } %38
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local <2 x float> @vget_low_f32(<2 x float> %0, <2 x float> %1) #2 {
  %3 = alloca %struct.float32x2_t, align 4
  %4 = alloca %struct.float32x4_t, align 4
  %5 = alloca i64, align 8
  %6 = bitcast %struct.float32x4_t* %4 to { <2 x float>, <2 x float> }*
  %7 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 0
  store <2 x float> %0, <2 x float>* %7, align 4
  %8 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 1
  store <2 x float> %1, <2 x float>* %8, align 4
  %9 = bitcast %struct.float32x2_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %21, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 2
  br i1 %12, label %13, label %24

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = getelementptr inbounds [4 x float], [4 x float]* %14, i64 0, i64 %15
  %17 = load float, float* %16, align 4
  %18 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %19 = load i64, i64* %5, align 8
  %20 = getelementptr inbounds [2 x float], [2 x float]* %18, i64 0, i64 %19
  store float %17, float* %20, align 4
  br label %21

21:                                               ; preds = %13
  %22 = load i64, i64* %5, align 8
  %23 = add i64 %22, 1
  store i64 %23, i64* %5, align 8
  br label %10, !llvm.loop !14

24:                                               ; preds = %10
  %25 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %26 = bitcast [2 x float]* %25 to <2 x float>*
  %27 = load <2 x float>, <2 x float>* %26, align 4
  ret <2 x float> %27
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local <2 x float> @vget_high_f32(<2 x float> %0, <2 x float> %1) #2 {
  %3 = alloca %struct.float32x2_t, align 4
  %4 = alloca %struct.float32x4_t, align 4
  %5 = alloca i64, align 8
  %6 = bitcast %struct.float32x4_t* %4 to { <2 x float>, <2 x float> }*
  %7 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 0
  store <2 x float> %0, <2 x float>* %7, align 4
  %8 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 1
  store <2 x float> %1, <2 x float>* %8, align 4
  %9 = bitcast %struct.float32x2_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %22, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 2
  br i1 %12, label %13, label %25

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = add i64 %15, 2
  %17 = getelementptr inbounds [4 x float], [4 x float]* %14, i64 0, i64 %16
  %18 = load float, float* %17, align 4
  %19 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %20 = load i64, i64* %5, align 8
  %21 = getelementptr inbounds [2 x float], [2 x float]* %19, i64 0, i64 %20
  store float %18, float* %21, align 4
  br label %22

22:                                               ; preds = %13
  %23 = load i64, i64* %5, align 8
  %24 = add i64 %23, 1
  store i64 %24, i64* %5, align 8
  br label %10, !llvm.loop !15

25:                                               ; preds = %10
  %26 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %27 = bitcast [2 x float]* %26 to <2 x float>*
  %28 = load <2 x float>, <2 x float>* %27, align 4
  ret <2 x float> %28
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vaddw_s8(i64 %0, i64 %1, i64 %2) #0 {
  %4 = alloca %struct.int16x8_t, align 2
  %5 = alloca %struct.int16x8_t, align 2
  %6 = alloca %struct.int8x8_t, align 1
  %7 = alloca i64, align 8
  %8 = bitcast %struct.int16x8_t* %5 to { i64, i64 }*
  %9 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %8, i32 0, i32 0
  store i64 %0, i64* %9, align 2
  %10 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %8, i32 0, i32 1
  store i64 %1, i64* %10, align 2
  %11 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %6, i32 0, i32 0
  %12 = bitcast [8 x i8]* %11 to i64*
  store i64 %2, i64* %12, align 1
  %13 = bitcast %struct.int16x8_t* %4 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %13, i8 0, i64 16, i1 false)
  store i64 0, i64* %7, align 8
  br label %14

14:                                               ; preds = %33, %3
  %15 = load i64, i64* %7, align 8
  %16 = icmp ult i64 %15, 8
  br i1 %16, label %17, label %36

17:                                               ; preds = %14
  %18 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %5, i32 0, i32 0
  %19 = load i64, i64* %7, align 8
  %20 = getelementptr inbounds [8 x i16], [8 x i16]* %18, i64 0, i64 %19
  %21 = load i16, i16* %20, align 2
  %22 = sext i16 %21 to i64
  %23 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %6, i32 0, i32 0
  %24 = load i64, i64* %7, align 8
  %25 = getelementptr inbounds [8 x i8], [8 x i8]* %23, i64 0, i64 %24
  %26 = load i8, i8* %25, align 1
  %27 = sext i8 %26 to i64
  %28 = add nsw i64 %22, %27
  %29 = call signext i16 @wrap16(i64 noundef %28)
  %30 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %31 = load i64, i64* %7, align 8
  %32 = getelementptr inbounds [8 x i16], [8 x i16]* %30, i64 0, i64 %31
  store i16 %29, i16* %32, align 2
  br label %33

33:                                               ; preds = %17
  %34 = load i64, i64* %7, align 8
  %35 = add i64 %34, 1
  store i64 %35, i64* %7, align 8
  br label %14, !llvm.loop !16

36:                                               ; preds = %14
  %37 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %38 = bitcast [8 x i16]* %37 to { i64, i64 }*
  %39 = load { i64, i64 }, { i64, i64 }* %38, align 2
  ret { i64, i64 } %39
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vmovl_s16(i64 %0) #0 {
  %2 = alloca %struct.int32x4_t, align 4
  %3 = alloca %struct.int16x4_t, align 2
  %4 = alloca i64, align 8
  %5 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %6 = bitcast [4 x i16]* %5 to i64*
  store i64 %0, i64* %6, align 2
  %7 = bitcast %struct.int32x4_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %7, i8 0, i64 16, i1 false)
  store i64 0, i64* %4, align 8
  br label %8

8:                                                ; preds = %20, %1
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %9, 4
  br i1 %10, label %11, label %23

11:                                               ; preds = %8
  %12 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %13 = load i64, i64* %4, align 8
  %14 = getelementptr inbounds [4 x i16], [4 x i16]* %12, i64 0, i64 %13
  %15 = load i16, i16* %14, align 2
  %16 = sext i16 %15 to i32
  %17 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %2, i32 0, i32 0
  %18 = load i64, i64* %4, align 8
  %19 = getelementptr inbounds [4 x i32], [4 x i32]* %17, i64 0, i64 %18
  store i32 %16, i32* %19, align 4
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %4, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %4, align 8
  br label %8, !llvm.loop !17

23:                                               ; preds = %8
  %24 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %2, i32 0, i32 0
  %25 = bitcast [4 x i32]* %24 to { i64, i64 }*
  %26 = load { i64, i64 }, { i64, i64 }* %25, align 4
  ret { i64, i64 } %26
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.float32x4_t, align 4
  %4 = alloca %struct.int32x4_t, align 4
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int32x4_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 4
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 4
  %9 = bitcast %struct.float32x4_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %9, i8 0, i64 16, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %22, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %25

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = getelementptr inbounds [4 x i32], [4 x i32]* %14, i64 0, i64 %15
  %17 = load i32, i32* %16, align 4
  %18 = sitofp i32 %17 to float
  %19 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %3, i32 0, i32 0
  %20 = load i64, i64* %5, align 8
  %21 = getelementptr inbounds [4 x float], [4 x float]* %19, i64 0, i64 %20
  store float %18, float* %21, align 4
  br label %22

22:                                               ; preds = %13
  %23 = load i64, i64* %5, align 8
  %24 = add i64 %23, 1
  store i64 %24, i64* %5, align 8
  br label %10, !llvm.loop !18

25:                                               ; preds = %10
  %26 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %3, i32 0, i32 0
  %27 = bitcast [4 x float]* %26 to { <2 x float>, <2 x float> }*
  %28 = load { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %27, align 4
  ret { <2 x float>, <2 x float> } %28
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @__riscv_vsetvl_e8m2(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  store i64 %0, i64* %2, align 8
  %3 = load i64, i64* %2, align 8
  %4 = icmp ult i64 %3, 32
  br i1 %4, label %5, label %7

5:                                                ; preds = %1
  %6 = load i64, i64* %2, align 8
  br label %8

7:                                                ; preds = %1
  br label %8

8:                                                ; preds = %7, %5
  %9 = phi i64 [ %6, %5 ], [ 32, %7 ]
  ret i64 %9
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vle8_v_i8m2(%struct.vint8m2_t* noalias sret(%struct.vint8m2_t) align 1 %0, i8* noundef %1, i64 noundef %2) #0 {
  %4 = alloca i8*, align 8
  %5 = alloca i64, align 8
  %6 = alloca i64, align 8
  store i8* %1, i8** %4, align 8
  store i64 %2, i64* %5, align 8
  %7 = bitcast %struct.vint8m2_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 1 %7, i8 0, i64 32, i1 false)
  store i64 0, i64* %6, align 8
  br label %8

8:                                                ; preds = %20, %3
  %9 = load i64, i64* %6, align 8
  %10 = load i64, i64* %5, align 8
  %11 = icmp ult i64 %9, %10
  br i1 %11, label %12, label %23

12:                                               ; preds = %8
  %13 = load i8*, i8** %4, align 8
  %14 = load i64, i64* %6, align 8
  %15 = getelementptr inbounds i8, i8* %13, i64 %14
  %16 = load i8, i8* %15, align 1
  %17 = getelementptr inbounds %struct.vint8m2_t, %struct.vint8m2_t* %0, i32 0, i32 0
  %18 = load i64, i64* %6, align 8
  %19 = getelementptr inbounds [32 x i8], [32 x i8]* %17, i64 0, i64 %18
  store i8 %16, i8* %19, align 1
  br label %20

20:                                               ; preds = %12
  %21 = load i64, i64* %6, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %6, align 8
  br label %8, !llvm.loop !19

23:                                               ; preds = %8
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vsub_vx_i16m4(%struct.vint16m4_t* noalias sret(%struct.vint16m4_t) align 2 %0, %struct.vint16m4_t* noundef byval(%struct.vint16m4_t) align 8 %1, i16 noundef signext %2, i64 noundef %3) #0 {
  %5 = alloca i16, align 2
  %6 = alloca i64, align 8
  %7 = alloca i64, align 8
  store i16 %2, i16* %5, align 2
  store i64 %3, i64* %6, align 8
  %8 = bitcast %struct.vint16m4_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %8, i8 0, i64 64, i1 false)
  store i64 0, i64* %7, align 8
  br label %9

9:                                                ; preds = %26, %4
  %10 = load i64, i64* %7, align 8
  %11 = load i64, i64* %6, align 8
  %12 = icmp ult i64 %10, %11
  br i1 %12, label %13, label %29

13:                                               ; preds = %9
  %14 = getelementptr inbounds %struct.vint16m4_t, %struct.vint16m4_t* %1, i32 0, i32 0
  %15 = load i64, i64* %7, align 8
  %16 = getelementptr inbounds [32 x i16], [32 x i16]* %14, i64 0, i64 %15
  %17 = load i16, i16* %16, align 2
  %18 = sext i16 %17 to i64
  %19 = load i16, i16* %5, align 2
  %20 = sext i16 %19 to i64
  %21 = sub i64 %18, %20
  %22 = call signext i16 @wrap16(i64 noundef %21)
  %23 = getelementptr inbounds %struct.vint16m4_t, %struct.vint16m4_t* %0, i32 0, i32 0
  %24 = load i64, i64* %7, align 8
  %25 = getelementptr inbounds [32 x i16], [32 x i16]* %23, i64 0, i64 %24
  store i16 %22, i16* %25, align 2
  br label %26

26:                                               ; preds = %13
  %27 = load i64, i64* %7, align 8
  %28 = add i64 %27, 1
  store i64 %28, i64* %7, align 8
  br label %9, !llvm.loop !20

29:                                               ; preds = %9
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vse32_v_f32m8(float* noundef %0, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca float*, align 8
  %5 = alloca i64, align 8
  %6 = alloca i64, align 8
  store float* %0, float** %4, align 8
  store i64 %2, i64* %5, align 8
  store i64 0, i64* %6, align 8
  br label %7

7:                                                ; preds = %19, %3
  %8 = load i64, i64* %6, align 8
  %9 = load i64, i64* %5, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %22

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %1, i32 0, i32 0
  %13 = load i64, i64* %6, align 8
  %14 = getelementptr inbounds [32 x float], [32 x float]* %12, i64 0, i64 %13
  %15 = load float, float* %14, align 4
  %16 = load float*, float** %4, align 8
  %17 = load i64, i64* %6, align 8
  %18 = getelementptr inbounds float, float* %16, i64 %17
  store float %15, float* %18, align 4
  br label %19

19:                                               ; preds = %11
  %20 = load i64, i64* %6, align 8
  %21 = add i64 %20, 1
  store i64 %21, i64* %6, align 8
  br label %7, !llvm.loop !21

22:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vsext_vf2_i16m4(%struct.vint16m4_t* noalias sret(%struct.vint16m4_t) align 2 %0, %struct.vint8m2_t* noundef byval(%struct.vint8m2_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %2, i64* %4, align 8
  %6 = bitcast %struct.vint16m4_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %6, i8 0, i64 64, i1 false)
  store i64 0, i64* %5, align 8
  br label %7

7:                                                ; preds = %20, %3
  %8 = load i64, i64* %5, align 8
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %23

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vint8m2_t, %struct.vint8m2_t* %1, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [32 x i8], [32 x i8]* %12, i64 0, i64 %13
  %15 = load i8, i8* %14, align 1
  %16 = sext i8 %15 to i16
  %17 = getelementptr inbounds %struct.vint16m4_t, %struct.vint16m4_t* %0, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [32 x i16], [32 x i16]* %17, i64 0, i64 %18
  store i16 %16, i16* %19, align 2
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %7, !llvm.loop !22

23:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vsext_vf2_i32m8(%struct.vint32m8_t* noalias sret(%struct.vint32m8_t) align 4 %0, %struct.vint16m4_t* noundef byval(%struct.vint16m4_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %2, i64* %4, align 8
  %6 = bitcast %struct.vint32m8_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %6, i8 0, i64 128, i1 false)
  store i64 0, i64* %5, align 8
  br label %7

7:                                                ; preds = %20, %3
  %8 = load i64, i64* %5, align 8
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %23

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vint16m4_t, %struct.vint16m4_t* %1, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [32 x i16], [32 x i16]* %12, i64 0, i64 %13
  %15 = load i16, i16* %14, align 2
  %16 = sext i16 %15 to i32
  %17 = getelementptr inbounds %struct.vint32m8_t, %struct.vint32m8_t* %0, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [32 x i32], [32 x i32]* %17, i64 0, i64 %18
  store i32 %16, i32* %19, align 4
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %7, !llvm.loop !23

23:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vfcvt_f_x_v_f32m8(%struct.vfloat32m8_t* noalias sret(%struct.vfloat32m8_t) align 4 %0, %struct.vint32m8_t* noundef byval(%struct.vint32m8_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %2, i64* %4, align 8
  %6 = bitcast %struct.vfloat32m8_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %6, i8 0, i64 128, i1 false)
  store i64 0, i64* %5, align 8
  br label %7

7:                                                ; preds = %20, %3
  %8 = load i64, i64* %5, align 8
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %23

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vint32m8_t, %struct.vint32m8_t* %1, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [32 x i32], [32 x i32]* %12, i64 0, i64 %13
  %15 = load i32, i32* %14, align 4
  %16 = sitofp i32 %15 to float
  %17 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %0, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [32 x float], [32 x float]* %17, i64 0, i64 %18
  store float %16, float* %19, align 4
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %7, !llvm.loop !24

23:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vfmul_vf_f32m8(%struct.vfloat32m8_t* noalias sret(%struct.vfloat32m8_t) align 4 %0, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %1, float noundef %2, i64 noundef %3) #0 {
  %5 = alloca float, align 4
  %6 = alloca i64, align 8
  %7 = alloca i64, align 8
  store float %2, float* %5, align 4
  store i64 %3, i64* %6, align 8
  %8 = bitcast %struct.vfloat32m8_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %8, i8 0, i64 128, i1 false)
  store i64 0, i64* %7, align 8
  br label %9

9:                                                ; preds = %23, %4
  %10 = load i64, i64* %7, align 8
  %11 = load i64, i64* %6, align 8
  %12 = icmp ult i64 %10, %11
  br i1 %12, label %13, label %26

13:                                               ; preds = %9
  %14 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %1, i32 0, i32 0
  %15 = load i64, i64* %7, align 8
  %16 = getelementptr inbounds [32 x float], [32 x float]* %14, i64 0, i64 %15
  %17 = load float, float* %16, align 4
  %18 = load float, float* %5, align 4
  %19 = fmul float %17, %18
  %20 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %0, i32 0, i32 0
  %21 = load i64, i64* %7, align 8
  %22 = getelementptr inbounds [32 x float], [32 x float]* %20, i64 0, i64 %21
  store float %19, float* %22, align 4
  br label %23

23:                                               ; preds = %13
  %24 = load i64, i64* %7, align 8
  %25 = add i64 %24, 1
  store i64 %25, i64* %7, align 8
  br label %9, !llvm.loop !25

26:                                               ; preds = %9
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @test_neon(i64 noundef %0, i8* noundef %1, float* noundef %2, %struct.xnn_qs8_f32_cvt_params* noalias noundef %3) #2 {
  %5 = alloca i64, align 8
  %6 = alloca i8*, align 8
  %7 = alloca float*, align 8
  %8 = alloca %struct.xnn_qs8_f32_cvt_params*, align 8
  %9 = alloca %struct.int16x8_t, align 2
  %10 = alloca %struct.float32x4_t, align 4
  %11 = alloca %struct.int8x8_t, align 1
  %12 = alloca %struct.int16x8_t, align 2
  %13 = alloca %struct.int32x4_t, align 4
  %14 = alloca %struct.int16x4_t, align 2
  %15 = alloca %struct.int32x4_t, align 4
  %16 = alloca %struct.int16x4_t, align 2
  %17 = alloca %struct.float32x4_t, align 4
  %18 = alloca %struct.float32x4_t, align 4
  %19 = alloca %struct.float32x4_t, align 4
  %20 = alloca %struct.float32x4_t, align 4
  %21 = alloca %struct.int8x8_t, align 1
  %22 = alloca %struct.int16x8_t, align 2
  %23 = alloca %struct.int32x4_t, align 4
  %24 = alloca %struct.int16x4_t, align 2
  %25 = alloca %struct.int32x4_t, align 4
  %26 = alloca %struct.int16x4_t, align 2
  %27 = alloca %struct.float32x4_t, align 4
  %28 = alloca %struct.float32x4_t, align 4
  %29 = alloca %struct.float32x4_t, align 4
  %30 = alloca %struct.float32x4_t, align 4
  %31 = alloca %struct.float32x2_t, align 4
  %32 = alloca %struct.float32x2_t, align 4
  store i64 %0, i64* %5, align 8
  store i8* %1, i8** %6, align 8
  store float* %2, float** %7, align 8
  store %struct.xnn_qs8_f32_cvt_params* %3, %struct.xnn_qs8_f32_cvt_params** %8, align 8
  %33 = load i64, i64* %5, align 8
  %34 = icmp ne i64 %33, 0
  br i1 %34, label %35, label %36

35:                                               ; preds = %4
  br label %38

36:                                               ; preds = %4
  call void @__assert_fail(i8* noundef getelementptr inbounds ([11 x i8], [11 x i8]* @.str, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 16, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

37:                                               ; No predecessors!
  br label %38

38:                                               ; preds = %37, %35
  %39 = load i64, i64* %5, align 8
  %40 = urem i64 %39, 1
  %41 = icmp eq i64 %40, 0
  br i1 %41, label %42, label %43

42:                                               ; preds = %38
  br label %45

43:                                               ; preds = %38
  call void @__assert_fail(i8* noundef getelementptr inbounds ([28 x i8], [28 x i8]* @.str.2, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 17, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

44:                                               ; No predecessors!
  br label %45

45:                                               ; preds = %44, %42
  %46 = load i8*, i8** %6, align 8
  %47 = icmp ne i8* %46, null
  br i1 %47, label %48, label %49

48:                                               ; preds = %45
  br label %51

49:                                               ; preds = %45
  call void @__assert_fail(i8* noundef getelementptr inbounds ([14 x i8], [14 x i8]* @.str.3, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 18, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

50:                                               ; No predecessors!
  br label %51

51:                                               ; preds = %50, %48
  %52 = load float*, float** %7, align 8
  %53 = icmp ne float* %52, null
  br i1 %53, label %54, label %55

54:                                               ; preds = %51
  br label %57

55:                                               ; preds = %51
  call void @__assert_fail(i8* noundef getelementptr inbounds ([15 x i8], [15 x i8]* @.str.4, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 19, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

56:                                               ; No predecessors!
  br label %57

57:                                               ; preds = %56, %54
  %58 = load %struct.xnn_qs8_f32_cvt_params*, %struct.xnn_qs8_f32_cvt_params** %8, align 8
  %59 = getelementptr inbounds %struct.xnn_qs8_f32_cvt_params, %struct.xnn_qs8_f32_cvt_params* %58, i32 0, i32 0
  %60 = getelementptr inbounds %struct.anon, %struct.anon* %59, i32 0, i32 0
  %61 = load i32, i32* %60, align 4
  %62 = sub nsw i32 0, %61
  %63 = trunc i32 %62 to i16
  %64 = call { i64, i64 } @vdupq_n_s16(i16 noundef signext %63)
  %65 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %9, i32 0, i32 0
  %66 = bitcast [8 x i16]* %65 to { i64, i64 }*
  %67 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %66, i32 0, i32 0
  %68 = extractvalue { i64, i64 } %64, 0
  store i64 %68, i64* %67, align 2
  %69 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %66, i32 0, i32 1
  %70 = extractvalue { i64, i64 } %64, 1
  store i64 %70, i64* %69, align 2
  %71 = load %struct.xnn_qs8_f32_cvt_params*, %struct.xnn_qs8_f32_cvt_params** %8, align 8
  %72 = getelementptr inbounds %struct.xnn_qs8_f32_cvt_params, %struct.xnn_qs8_f32_cvt_params* %71, i32 0, i32 0
  %73 = getelementptr inbounds %struct.anon, %struct.anon* %72, i32 0, i32 1
  %74 = load float, float* %73, align 4
  %75 = call { <2 x float>, <2 x float> } @vdupq_n_f32(float noundef %74)
  %76 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %10, i32 0, i32 0
  %77 = bitcast [4 x float]* %76 to { <2 x float>, <2 x float> }*
  %78 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %77, i32 0, i32 0
  %79 = extractvalue { <2 x float>, <2 x float> } %75, 0
  store <2 x float> %79, <2 x float>* %78, align 4
  %80 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %77, i32 0, i32 1
  %81 = extractvalue { <2 x float>, <2 x float> } %75, 1
  store <2 x float> %81, <2 x float>* %80, align 4
  br label %82

82:                                               ; preds = %221, %57
  %83 = load i64, i64* %5, align 8
  %84 = icmp uge i64 %83, 8
  br i1 %84, label %85, label %224

85:                                               ; preds = %82
  %86 = load i8*, i8** %6, align 8
  %87 = call i64 @vld1_s8(i8* noundef %86)
  %88 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %11, i32 0, i32 0
  %89 = bitcast [8 x i8]* %88 to i64*
  store i64 %87, i64* %89, align 1
  %90 = load i8*, i8** %6, align 8
  %91 = getelementptr inbounds i8, i8* %90, i64 8
  store i8* %91, i8** %6, align 8
  %92 = bitcast %struct.int16x8_t* %9 to { i64, i64 }*
  %93 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %92, i32 0, i32 0
  %94 = load i64, i64* %93, align 2
  %95 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %92, i32 0, i32 1
  %96 = load i64, i64* %95, align 2
  %97 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %11, i32 0, i32 0
  %98 = bitcast [8 x i8]* %97 to i64*
  %99 = load i64, i64* %98, align 1
  %100 = call { i64, i64 } @vaddw_s8(i64 %94, i64 %96, i64 %99)
  %101 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %12, i32 0, i32 0
  %102 = bitcast [8 x i16]* %101 to { i64, i64 }*
  %103 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %102, i32 0, i32 0
  %104 = extractvalue { i64, i64 } %100, 0
  store i64 %104, i64* %103, align 2
  %105 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %102, i32 0, i32 1
  %106 = extractvalue { i64, i64 } %100, 1
  store i64 %106, i64* %105, align 2
  %107 = bitcast %struct.int16x8_t* %12 to { i64, i64 }*
  %108 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %107, i32 0, i32 0
  %109 = load i64, i64* %108, align 2
  %110 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %107, i32 0, i32 1
  %111 = load i64, i64* %110, align 2
  %112 = call i64 @vget_low_s16(i64 %109, i64 %111)
  %113 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %14, i32 0, i32 0
  %114 = bitcast [4 x i16]* %113 to i64*
  store i64 %112, i64* %114, align 2
  %115 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %14, i32 0, i32 0
  %116 = bitcast [4 x i16]* %115 to i64*
  %117 = load i64, i64* %116, align 2
  %118 = call { i64, i64 } @vmovl_s16(i64 %117)
  %119 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %13, i32 0, i32 0
  %120 = bitcast [4 x i32]* %119 to { i64, i64 }*
  %121 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %120, i32 0, i32 0
  %122 = extractvalue { i64, i64 } %118, 0
  store i64 %122, i64* %121, align 4
  %123 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %120, i32 0, i32 1
  %124 = extractvalue { i64, i64 } %118, 1
  store i64 %124, i64* %123, align 4
  %125 = bitcast %struct.int16x8_t* %12 to { i64, i64 }*
  %126 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %125, i32 0, i32 0
  %127 = load i64, i64* %126, align 2
  %128 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %125, i32 0, i32 1
  %129 = load i64, i64* %128, align 2
  %130 = call i64 @vget_high_s16(i64 %127, i64 %129)
  %131 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %16, i32 0, i32 0
  %132 = bitcast [4 x i16]* %131 to i64*
  store i64 %130, i64* %132, align 2
  %133 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %16, i32 0, i32 0
  %134 = bitcast [4 x i16]* %133 to i64*
  %135 = load i64, i64* %134, align 2
  %136 = call { i64, i64 } @vmovl_s16(i64 %135)
  %137 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %15, i32 0, i32 0
  %138 = bitcast [4 x i32]* %137 to { i64, i64 }*
  %139 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %138, i32 0, i32 0
  %140 = extractvalue { i64, i64 } %136, 0
  store i64 %140, i64* %139, align 4
  %141 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %138, i32 0, i32 1
  %142 = extractvalue { i64, i64 } %136, 1
  store i64 %142, i64* %141, align 4
  %143 = bitcast %struct.int32x4_t* %13 to { i64, i64 }*
  %144 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %143, i32 0, i32 0
  %145 = load i64, i64* %144, align 4
  %146 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %143, i32 0, i32 1
  %147 = load i64, i64* %146, align 4
  %148 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %145, i64 %147)
  %149 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %17, i32 0, i32 0
  %150 = bitcast [4 x float]* %149 to { <2 x float>, <2 x float> }*
  %151 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %150, i32 0, i32 0
  %152 = extractvalue { <2 x float>, <2 x float> } %148, 0
  store <2 x float> %152, <2 x float>* %151, align 4
  %153 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %150, i32 0, i32 1
  %154 = extractvalue { <2 x float>, <2 x float> } %148, 1
  store <2 x float> %154, <2 x float>* %153, align 4
  %155 = bitcast %struct.int32x4_t* %15 to { i64, i64 }*
  %156 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %155, i32 0, i32 0
  %157 = load i64, i64* %156, align 4
  %158 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %155, i32 0, i32 1
  %159 = load i64, i64* %158, align 4
  %160 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %157, i64 %159)
  %161 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %18, i32 0, i32 0
  %162 = bitcast [4 x float]* %161 to { <2 x float>, <2 x float> }*
  %163 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %162, i32 0, i32 0
  %164 = extractvalue { <2 x float>, <2 x float> } %160, 0
  store <2 x float> %164, <2 x float>* %163, align 4
  %165 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %162, i32 0, i32 1
  %166 = extractvalue { <2 x float>, <2 x float> } %160, 1
  store <2 x float> %166, <2 x float>* %165, align 4
  %167 = bitcast %struct.float32x4_t* %17 to { <2 x float>, <2 x float> }*
  %168 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %167, i32 0, i32 0
  %169 = load <2 x float>, <2 x float>* %168, align 4
  %170 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %167, i32 0, i32 1
  %171 = load <2 x float>, <2 x float>* %170, align 4
  %172 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %173 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %172, i32 0, i32 0
  %174 = load <2 x float>, <2 x float>* %173, align 4
  %175 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %172, i32 0, i32 1
  %176 = load <2 x float>, <2 x float>* %175, align 4
  %177 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %169, <2 x float> %171, <2 x float> %174, <2 x float> %176)
  %178 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %19, i32 0, i32 0
  %179 = bitcast [4 x float]* %178 to { <2 x float>, <2 x float> }*
  %180 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %179, i32 0, i32 0
  %181 = extractvalue { <2 x float>, <2 x float> } %177, 0
  store <2 x float> %181, <2 x float>* %180, align 4
  %182 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %179, i32 0, i32 1
  %183 = extractvalue { <2 x float>, <2 x float> } %177, 1
  store <2 x float> %183, <2 x float>* %182, align 4
  %184 = bitcast %struct.float32x4_t* %17 to i8*
  %185 = bitcast %struct.float32x4_t* %19 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %184, i8* align 4 %185, i64 16, i1 false)
  %186 = bitcast %struct.float32x4_t* %18 to { <2 x float>, <2 x float> }*
  %187 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %186, i32 0, i32 0
  %188 = load <2 x float>, <2 x float>* %187, align 4
  %189 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %186, i32 0, i32 1
  %190 = load <2 x float>, <2 x float>* %189, align 4
  %191 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %192 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %191, i32 0, i32 0
  %193 = load <2 x float>, <2 x float>* %192, align 4
  %194 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %191, i32 0, i32 1
  %195 = load <2 x float>, <2 x float>* %194, align 4
  %196 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %188, <2 x float> %190, <2 x float> %193, <2 x float> %195)
  %197 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %20, i32 0, i32 0
  %198 = bitcast [4 x float]* %197 to { <2 x float>, <2 x float> }*
  %199 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %198, i32 0, i32 0
  %200 = extractvalue { <2 x float>, <2 x float> } %196, 0
  store <2 x float> %200, <2 x float>* %199, align 4
  %201 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %198, i32 0, i32 1
  %202 = extractvalue { <2 x float>, <2 x float> } %196, 1
  store <2 x float> %202, <2 x float>* %201, align 4
  %203 = bitcast %struct.float32x4_t* %18 to i8*
  %204 = bitcast %struct.float32x4_t* %20 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %203, i8* align 4 %204, i64 16, i1 false)
  %205 = load float*, float** %7, align 8
  %206 = bitcast %struct.float32x4_t* %17 to { <2 x float>, <2 x float> }*
  %207 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %206, i32 0, i32 0
  %208 = load <2 x float>, <2 x float>* %207, align 4
  %209 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %206, i32 0, i32 1
  %210 = load <2 x float>, <2 x float>* %209, align 4
  call void @vst1q_f32(float* noundef %205, <2 x float> %208, <2 x float> %210)
  %211 = load float*, float** %7, align 8
  %212 = getelementptr inbounds float, float* %211, i64 4
  store float* %212, float** %7, align 8
  %213 = load float*, float** %7, align 8
  %214 = bitcast %struct.float32x4_t* %18 to { <2 x float>, <2 x float> }*
  %215 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %214, i32 0, i32 0
  %216 = load <2 x float>, <2 x float>* %215, align 4
  %217 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %214, i32 0, i32 1
  %218 = load <2 x float>, <2 x float>* %217, align 4
  call void @vst1q_f32(float* noundef %213, <2 x float> %216, <2 x float> %218)
  %219 = load float*, float** %7, align 8
  %220 = getelementptr inbounds float, float* %219, i64 4
  store float* %220, float** %7, align 8
  br label %221

221:                                              ; preds = %85
  %222 = load i64, i64* %5, align 8
  %223 = sub i64 %222, 8
  store i64 %223, i64* %5, align 8
  br label %82, !llvm.loop !26

224:                                              ; preds = %82
  %225 = load i64, i64* %5, align 8
  %226 = icmp ne i64 %225, 0
  br i1 %226, label %227, label %410

227:                                              ; preds = %224
  %228 = load i64, i64* %5, align 8
  %229 = icmp uge i64 %228, 1
  br i1 %229, label %230, label %231

230:                                              ; preds = %227
  br label %233

231:                                              ; preds = %227
  call void @__assert_fail(i8* noundef getelementptr inbounds ([28 x i8], [28 x i8]* @.str.5, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 41, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

232:                                              ; No predecessors!
  br label %233

233:                                              ; preds = %232, %230
  %234 = load i64, i64* %5, align 8
  %235 = icmp ule i64 %234, 7
  br i1 %235, label %236, label %237

236:                                              ; preds = %233
  br label %239

237:                                              ; preds = %233
  call void @__assert_fail(i8* noundef getelementptr inbounds ([28 x i8], [28 x i8]* @.str.6, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 42, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

238:                                              ; No predecessors!
  br label %239

239:                                              ; preds = %238, %236
  %240 = load i8*, i8** %6, align 8
  %241 = call i64 @vld1_s8(i8* noundef %240)
  %242 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %21, i32 0, i32 0
  %243 = bitcast [8 x i8]* %242 to i64*
  store i64 %241, i64* %243, align 1
  %244 = bitcast %struct.int16x8_t* %9 to { i64, i64 }*
  %245 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %244, i32 0, i32 0
  %246 = load i64, i64* %245, align 2
  %247 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %244, i32 0, i32 1
  %248 = load i64, i64* %247, align 2
  %249 = getelementptr inbounds %struct.int8x8_t, %struct.int8x8_t* %21, i32 0, i32 0
  %250 = bitcast [8 x i8]* %249 to i64*
  %251 = load i64, i64* %250, align 1
  %252 = call { i64, i64 } @vaddw_s8(i64 %246, i64 %248, i64 %251)
  %253 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %22, i32 0, i32 0
  %254 = bitcast [8 x i16]* %253 to { i64, i64 }*
  %255 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %254, i32 0, i32 0
  %256 = extractvalue { i64, i64 } %252, 0
  store i64 %256, i64* %255, align 2
  %257 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %254, i32 0, i32 1
  %258 = extractvalue { i64, i64 } %252, 1
  store i64 %258, i64* %257, align 2
  %259 = bitcast %struct.int16x8_t* %22 to { i64, i64 }*
  %260 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %259, i32 0, i32 0
  %261 = load i64, i64* %260, align 2
  %262 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %259, i32 0, i32 1
  %263 = load i64, i64* %262, align 2
  %264 = call i64 @vget_low_s16(i64 %261, i64 %263)
  %265 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %24, i32 0, i32 0
  %266 = bitcast [4 x i16]* %265 to i64*
  store i64 %264, i64* %266, align 2
  %267 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %24, i32 0, i32 0
  %268 = bitcast [4 x i16]* %267 to i64*
  %269 = load i64, i64* %268, align 2
  %270 = call { i64, i64 } @vmovl_s16(i64 %269)
  %271 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %23, i32 0, i32 0
  %272 = bitcast [4 x i32]* %271 to { i64, i64 }*
  %273 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %272, i32 0, i32 0
  %274 = extractvalue { i64, i64 } %270, 0
  store i64 %274, i64* %273, align 4
  %275 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %272, i32 0, i32 1
  %276 = extractvalue { i64, i64 } %270, 1
  store i64 %276, i64* %275, align 4
  %277 = bitcast %struct.int16x8_t* %22 to { i64, i64 }*
  %278 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %277, i32 0, i32 0
  %279 = load i64, i64* %278, align 2
  %280 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %277, i32 0, i32 1
  %281 = load i64, i64* %280, align 2
  %282 = call i64 @vget_high_s16(i64 %279, i64 %281)
  %283 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %26, i32 0, i32 0
  %284 = bitcast [4 x i16]* %283 to i64*
  store i64 %282, i64* %284, align 2
  %285 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %26, i32 0, i32 0
  %286 = bitcast [4 x i16]* %285 to i64*
  %287 = load i64, i64* %286, align 2
  %288 = call { i64, i64 } @vmovl_s16(i64 %287)
  %289 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %25, i32 0, i32 0
  %290 = bitcast [4 x i32]* %289 to { i64, i64 }*
  %291 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %290, i32 0, i32 0
  %292 = extractvalue { i64, i64 } %288, 0
  store i64 %292, i64* %291, align 4
  %293 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %290, i32 0, i32 1
  %294 = extractvalue { i64, i64 } %288, 1
  store i64 %294, i64* %293, align 4
  %295 = bitcast %struct.int32x4_t* %23 to { i64, i64 }*
  %296 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %295, i32 0, i32 0
  %297 = load i64, i64* %296, align 4
  %298 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %295, i32 0, i32 1
  %299 = load i64, i64* %298, align 4
  %300 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %297, i64 %299)
  %301 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %27, i32 0, i32 0
  %302 = bitcast [4 x float]* %301 to { <2 x float>, <2 x float> }*
  %303 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %302, i32 0, i32 0
  %304 = extractvalue { <2 x float>, <2 x float> } %300, 0
  store <2 x float> %304, <2 x float>* %303, align 4
  %305 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %302, i32 0, i32 1
  %306 = extractvalue { <2 x float>, <2 x float> } %300, 1
  store <2 x float> %306, <2 x float>* %305, align 4
  %307 = bitcast %struct.float32x4_t* %27 to { <2 x float>, <2 x float> }*
  %308 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %307, i32 0, i32 0
  %309 = load <2 x float>, <2 x float>* %308, align 4
  %310 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %307, i32 0, i32 1
  %311 = load <2 x float>, <2 x float>* %310, align 4
  %312 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %313 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %312, i32 0, i32 0
  %314 = load <2 x float>, <2 x float>* %313, align 4
  %315 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %312, i32 0, i32 1
  %316 = load <2 x float>, <2 x float>* %315, align 4
  %317 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %309, <2 x float> %311, <2 x float> %314, <2 x float> %316)
  %318 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %28, i32 0, i32 0
  %319 = bitcast [4 x float]* %318 to { <2 x float>, <2 x float> }*
  %320 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %319, i32 0, i32 0
  %321 = extractvalue { <2 x float>, <2 x float> } %317, 0
  store <2 x float> %321, <2 x float>* %320, align 4
  %322 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %319, i32 0, i32 1
  %323 = extractvalue { <2 x float>, <2 x float> } %317, 1
  store <2 x float> %323, <2 x float>* %322, align 4
  %324 = bitcast %struct.float32x4_t* %27 to i8*
  %325 = bitcast %struct.float32x4_t* %28 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %324, i8* align 4 %325, i64 16, i1 false)
  %326 = load i64, i64* %5, align 8
  %327 = and i64 %326, 4
  %328 = icmp ne i64 %327, 0
  br i1 %328, label %329, label %371

329:                                              ; preds = %239
  %330 = load float*, float** %7, align 8
  %331 = bitcast %struct.float32x4_t* %27 to { <2 x float>, <2 x float> }*
  %332 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %331, i32 0, i32 0
  %333 = load <2 x float>, <2 x float>* %332, align 4
  %334 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %331, i32 0, i32 1
  %335 = load <2 x float>, <2 x float>* %334, align 4
  call void @vst1q_f32(float* noundef %330, <2 x float> %333, <2 x float> %335)
  %336 = load float*, float** %7, align 8
  %337 = getelementptr inbounds float, float* %336, i64 4
  store float* %337, float** %7, align 8
  %338 = bitcast %struct.int32x4_t* %25 to { i64, i64 }*
  %339 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %338, i32 0, i32 0
  %340 = load i64, i64* %339, align 4
  %341 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %338, i32 0, i32 1
  %342 = load i64, i64* %341, align 4
  %343 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %340, i64 %342)
  %344 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %29, i32 0, i32 0
  %345 = bitcast [4 x float]* %344 to { <2 x float>, <2 x float> }*
  %346 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %345, i32 0, i32 0
  %347 = extractvalue { <2 x float>, <2 x float> } %343, 0
  store <2 x float> %347, <2 x float>* %346, align 4
  %348 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %345, i32 0, i32 1
  %349 = extractvalue { <2 x float>, <2 x float> } %343, 1
  store <2 x float> %349, <2 x float>* %348, align 4
  %350 = bitcast %struct.float32x4_t* %27 to i8*
  %351 = bitcast %struct.float32x4_t* %29 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %350, i8* align 4 %351, i64 16, i1 false)
  %352 = bitcast %struct.float32x4_t* %27 to { <2 x float>, <2 x float> }*
  %353 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %352, i32 0, i32 0
  %354 = load <2 x float>, <2 x float>* %353, align 4
  %355 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %352, i32 0, i32 1
  %356 = load <2 x float>, <2 x float>* %355, align 4
  %357 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %358 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %357, i32 0, i32 0
  %359 = load <2 x float>, <2 x float>* %358, align 4
  %360 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %357, i32 0, i32 1
  %361 = load <2 x float>, <2 x float>* %360, align 4
  %362 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %354, <2 x float> %356, <2 x float> %359, <2 x float> %361)
  %363 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %30, i32 0, i32 0
  %364 = bitcast [4 x float]* %363 to { <2 x float>, <2 x float> }*
  %365 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %364, i32 0, i32 0
  %366 = extractvalue { <2 x float>, <2 x float> } %362, 0
  store <2 x float> %366, <2 x float>* %365, align 4
  %367 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %364, i32 0, i32 1
  %368 = extractvalue { <2 x float>, <2 x float> } %362, 1
  store <2 x float> %368, <2 x float>* %367, align 4
  %369 = bitcast %struct.float32x4_t* %27 to i8*
  %370 = bitcast %struct.float32x4_t* %30 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %369, i8* align 4 %370, i64 16, i1 false)
  br label %371

371:                                              ; preds = %329, %239
  %372 = bitcast %struct.float32x4_t* %27 to { <2 x float>, <2 x float> }*
  %373 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %372, i32 0, i32 0
  %374 = load <2 x float>, <2 x float>* %373, align 4
  %375 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %372, i32 0, i32 1
  %376 = load <2 x float>, <2 x float>* %375, align 4
  %377 = call <2 x float> @vget_low_f32(<2 x float> %374, <2 x float> %376)
  %378 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %31, i32 0, i32 0
  %379 = bitcast [2 x float]* %378 to <2 x float>*
  store <2 x float> %377, <2 x float>* %379, align 4
  %380 = load i64, i64* %5, align 8
  %381 = and i64 %380, 2
  %382 = icmp ne i64 %381, 0
  br i1 %382, label %383, label %400

383:                                              ; preds = %371
  %384 = load float*, float** %7, align 8
  %385 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %31, i32 0, i32 0
  %386 = bitcast [2 x float]* %385 to <2 x float>*
  %387 = load <2 x float>, <2 x float>* %386, align 4
  call void @vst1_f32(float* noundef %384, <2 x float> %387)
  %388 = load float*, float** %7, align 8
  %389 = getelementptr inbounds float, float* %388, i64 2
  store float* %389, float** %7, align 8
  %390 = bitcast %struct.float32x4_t* %27 to { <2 x float>, <2 x float> }*
  %391 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %390, i32 0, i32 0
  %392 = load <2 x float>, <2 x float>* %391, align 4
  %393 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %390, i32 0, i32 1
  %394 = load <2 x float>, <2 x float>* %393, align 4
  %395 = call <2 x float> @vget_high_f32(<2 x float> %392, <2 x float> %394)
  %396 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %32, i32 0, i32 0
  %397 = bitcast [2 x float]* %396 to <2 x float>*
  store <2 x float> %395, <2 x float>* %397, align 4
  %398 = bitcast %struct.float32x2_t* %31 to i8*
  %399 = bitcast %struct.float32x2_t* %32 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %398, i8* align 4 %399, i64 8, i1 false)
  br label %400

400:                                              ; preds = %383, %371
  %401 = load i64, i64* %5, align 8
  %402 = and i64 %401, 1
  %403 = icmp ne i64 %402, 0
  br i1 %403, label %404, label %409

404:                                              ; preds = %400
  %405 = load float*, float** %7, align 8
  %406 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %31, i32 0, i32 0
  %407 = bitcast [2 x float]* %406 to <2 x float>*
  %408 = load <2 x float>, <2 x float>* %407, align 4
  call void @vst1_lane_f32(float* noundef %405, <2 x float> %408, i32 noundef 0)
  br label %409

409:                                              ; preds = %404, %400
  br label %410

410:                                              ; preds = %409, %224
  ret void
}

; Function Attrs: noreturn nounwind
declare void @__assert_fail(i8* noundef, i8* noundef, i32 noundef, i8* noundef) #3

; Function Attrs: argmemonly nofree nounwind willreturn
declare void @llvm.memcpy.p0i8.p0i8.i64(i8* noalias nocapture writeonly, i8* noalias nocapture readonly, i64, i1 immarg) #4

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @test_rvv(i64 noundef %0, i8* noundef %1, float* noundef %2, %struct.xnn_qs8_f32_cvt_params* noalias noundef %3) #0 {
  %5 = alloca i64, align 8
  %6 = alloca i8*, align 8
  %7 = alloca float*, align 8
  %8 = alloca %struct.xnn_qs8_f32_cvt_params*, align 8
  %9 = alloca i16, align 2
  %10 = alloca float, align 4
  %11 = alloca i64, align 8
  %12 = alloca %struct.vint8m2_t, align 8
  %13 = alloca %struct.vint16m4_t, align 8
  %14 = alloca %struct.vint16m4_t, align 2
  %15 = alloca %struct.vint32m8_t, align 8
  %16 = alloca %struct.vfloat32m8_t, align 8
  %17 = alloca %struct.vfloat32m8_t, align 4
  store i64 %0, i64* %5, align 8
  store i8* %1, i8** %6, align 8
  store float* %2, float** %7, align 8
  store %struct.xnn_qs8_f32_cvt_params* %3, %struct.xnn_qs8_f32_cvt_params** %8, align 8
  %18 = load i64, i64* %5, align 8
  %19 = icmp ne i64 %18, 0
  br i1 %19, label %20, label %21

20:                                               ; preds = %4
  br label %23

21:                                               ; preds = %4
  call void @__assert_fail(i8* noundef getelementptr inbounds ([11 x i8], [11 x i8]* @.str, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 7, i8* noundef getelementptr inbounds ([94 x i8], [94 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

22:                                               ; No predecessors!
  br label %23

23:                                               ; preds = %22, %20
  %24 = load i64, i64* %5, align 8
  %25 = urem i64 %24, 1
  %26 = icmp eq i64 %25, 0
  br i1 %26, label %27, label %28

27:                                               ; preds = %23
  br label %30

28:                                               ; preds = %23
  call void @__assert_fail(i8* noundef getelementptr inbounds ([28 x i8], [28 x i8]* @.str.2, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 8, i8* noundef getelementptr inbounds ([94 x i8], [94 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

29:                                               ; No predecessors!
  br label %30

30:                                               ; preds = %29, %27
  %31 = load i8*, i8** %6, align 8
  %32 = icmp ne i8* %31, null
  br i1 %32, label %33, label %34

33:                                               ; preds = %30
  br label %36

34:                                               ; preds = %30
  call void @__assert_fail(i8* noundef getelementptr inbounds ([14 x i8], [14 x i8]* @.str.3, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 9, i8* noundef getelementptr inbounds ([94 x i8], [94 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

35:                                               ; No predecessors!
  br label %36

36:                                               ; preds = %35, %33
  %37 = load float*, float** %7, align 8
  %38 = icmp ne float* %37, null
  br i1 %38, label %39, label %40

39:                                               ; preds = %36
  br label %42

40:                                               ; preds = %36
  call void @__assert_fail(i8* noundef getelementptr inbounds ([15 x i8], [15 x i8]* @.str.4, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 10, i8* noundef getelementptr inbounds ([94 x i8], [94 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

41:                                               ; No predecessors!
  br label %42

42:                                               ; preds = %41, %39
  %43 = load %struct.xnn_qs8_f32_cvt_params*, %struct.xnn_qs8_f32_cvt_params** %8, align 8
  %44 = getelementptr inbounds %struct.xnn_qs8_f32_cvt_params, %struct.xnn_qs8_f32_cvt_params* %43, i32 0, i32 0
  %45 = getelementptr inbounds %struct.anon, %struct.anon* %44, i32 0, i32 0
  %46 = load i32, i32* %45, align 4
  %47 = trunc i32 %46 to i16
  store i16 %47, i16* %9, align 2
  %48 = load %struct.xnn_qs8_f32_cvt_params*, %struct.xnn_qs8_f32_cvt_params** %8, align 8
  %49 = getelementptr inbounds %struct.xnn_qs8_f32_cvt_params, %struct.xnn_qs8_f32_cvt_params* %48, i32 0, i32 0
  %50 = getelementptr inbounds %struct.anon, %struct.anon* %49, i32 0, i32 1
  %51 = load float, float* %50, align 4
  store float %51, float* %10, align 4
  br label %52

52:                                               ; preds = %55, %42
  %53 = load i64, i64* %5, align 8
  %54 = icmp ugt i64 %53, 0
  br i1 %54, label %55, label %82

55:                                               ; preds = %52
  %56 = load i64, i64* %5, align 8
  %57 = call i64 @__riscv_vsetvl_e8m2(i64 noundef %56)
  store i64 %57, i64* %11, align 8
  %58 = load i8*, i8** %6, align 8
  %59 = load i64, i64* %11, align 8
  call void @__riscv_vle8_v_i8m2(%struct.vint8m2_t* sret(%struct.vint8m2_t) align 1 %12, i8* noundef %58, i64 noundef %59)
  %60 = load i64, i64* %11, align 8
  %61 = load i8*, i8** %6, align 8
  %62 = getelementptr inbounds i8, i8* %61, i64 %60
  store i8* %62, i8** %6, align 8
  %63 = load i64, i64* %11, align 8
  call void @__riscv_vsext_vf2_i16m4(%struct.vint16m4_t* sret(%struct.vint16m4_t) align 2 %13, %struct.vint8m2_t* noundef byval(%struct.vint8m2_t) align 8 %12, i64 noundef %63)
  %64 = load i16, i16* %9, align 2
  %65 = load i64, i64* %11, align 8
  call void @__riscv_vsub_vx_i16m4(%struct.vint16m4_t* sret(%struct.vint16m4_t) align 2 %14, %struct.vint16m4_t* noundef byval(%struct.vint16m4_t) align 8 %13, i16 noundef signext %64, i64 noundef %65)
  %66 = bitcast %struct.vint16m4_t* %13 to i8*
  %67 = bitcast %struct.vint16m4_t* %14 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 2 %66, i8* align 2 %67, i64 64, i1 false)
  %68 = load i64, i64* %11, align 8
  call void @__riscv_vsext_vf2_i32m8(%struct.vint32m8_t* sret(%struct.vint32m8_t) align 4 %15, %struct.vint16m4_t* noundef byval(%struct.vint16m4_t) align 8 %13, i64 noundef %68)
  %69 = load i64, i64* %11, align 8
  call void @__riscv_vfcvt_f_x_v_f32m8(%struct.vfloat32m8_t* sret(%struct.vfloat32m8_t) align 4 %16, %struct.vint32m8_t* noundef byval(%struct.vint32m8_t) align 8 %15, i64 noundef %69)
  %70 = load float, float* %10, align 4
  %71 = load i64, i64* %11, align 8
  call void @__riscv_vfmul_vf_f32m8(%struct.vfloat32m8_t* sret(%struct.vfloat32m8_t) align 4 %17, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %16, float noundef %70, i64 noundef %71)
  %72 = bitcast %struct.vfloat32m8_t* %16 to i8*
  %73 = bitcast %struct.vfloat32m8_t* %17 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %72, i8* align 4 %73, i64 128, i1 false)
  %74 = load float*, float** %7, align 8
  %75 = load i64, i64* %11, align 8
  call void @__riscv_vse32_v_f32m8(float* noundef %74, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %16, i64 noundef %75)
  %76 = load i64, i64* %11, align 8
  %77 = load float*, float** %7, align 8
  %78 = getelementptr inbounds float, float* %77, i64 %76
  store float* %78, float** %7, align 8
  %79 = load i64, i64* %11, align 8
  %80 = load i64, i64* %5, align 8
  %81 = sub i64 %80, %79
  store i64 %81, i64* %5, align 8
  br label %52, !llvm.loop !27

82:                                               ; preds = %52
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @equivalent(i64 noundef %0, i8* noundef %1, float* noundef %2, float* noundef %3, %struct.xnn_qs8_f32_cvt_params* noundef %4) #0 {
  %6 = alloca i32, align 4
  %7 = alloca i64, align 8
  %8 = alloca i8*, align 8
  %9 = alloca float*, align 8
  %10 = alloca float*, align 8
  %11 = alloca %struct.xnn_qs8_f32_cvt_params*, align 8
  %12 = alloca i64, align 8
  store i64 %0, i64* %7, align 8
  store i8* %1, i8** %8, align 8
  store float* %2, float** %9, align 8
  store float* %3, float** %10, align 8
  store %struct.xnn_qs8_f32_cvt_params* %4, %struct.xnn_qs8_f32_cvt_params** %11, align 8
  %13 = load i64, i64* %7, align 8
  %14 = load i8*, i8** %8, align 8
  %15 = load float*, float** %9, align 8
  %16 = load %struct.xnn_qs8_f32_cvt_params*, %struct.xnn_qs8_f32_cvt_params** %11, align 8
  call void @test_neon(i64 noundef %13, i8* noundef %14, float* noundef %15, %struct.xnn_qs8_f32_cvt_params* noundef %16)
  %17 = load i64, i64* %7, align 8
  %18 = load i8*, i8** %8, align 8
  %19 = load float*, float** %10, align 8
  %20 = load %struct.xnn_qs8_f32_cvt_params*, %struct.xnn_qs8_f32_cvt_params** %11, align 8
  call void @test_rvv(i64 noundef %17, i8* noundef %18, float* noundef %19, %struct.xnn_qs8_f32_cvt_params* noundef %20)
  store i64 0, i64* %12, align 8
  br label %21

21:                                               ; preds = %57, %5
  %22 = load i64, i64* %12, align 8
  %23 = load i64, i64* %7, align 8
  %24 = icmp ult i64 %22, %23
  br i1 %24, label %25, label %60

25:                                               ; preds = %21
  %26 = load float*, float** %9, align 8
  %27 = load i64, i64* %12, align 8
  %28 = getelementptr inbounds float, float* %26, i64 %27
  %29 = load float, float* %28, align 4
  %30 = load float*, float** %10, align 8
  %31 = load i64, i64* %12, align 8
  %32 = getelementptr inbounds float, float* %30, i64 %31
  %33 = load float, float* %32, align 4
  %34 = fcmp oeq float %29, %33
  br i1 %34, label %56, label %35

35:                                               ; preds = %25
  %36 = load float*, float** %9, align 8
  %37 = load i64, i64* %12, align 8
  %38 = getelementptr inbounds float, float* %36, i64 %37
  %39 = load float, float* %38, align 4
  %40 = load float*, float** %9, align 8
  %41 = load i64, i64* %12, align 8
  %42 = getelementptr inbounds float, float* %40, i64 %41
  %43 = load float, float* %42, align 4
  %44 = fcmp une float %39, %43
  br i1 %44, label %45, label %55

45:                                               ; preds = %35
  %46 = load float*, float** %10, align 8
  %47 = load i64, i64* %12, align 8
  %48 = getelementptr inbounds float, float* %46, i64 %47
  %49 = load float, float* %48, align 4
  %50 = load float*, float** %10, align 8
  %51 = load i64, i64* %12, align 8
  %52 = getelementptr inbounds float, float* %50, i64 %51
  %53 = load float, float* %52, align 4
  %54 = fcmp une float %49, %53
  br i1 %54, label %56, label %55

55:                                               ; preds = %45, %35
  store i32 0, i32* %6, align 4
  br label %61

56:                                               ; preds = %45, %25
  br label %57

57:                                               ; preds = %56
  %58 = load i64, i64* %12, align 8
  %59 = add i64 %58, 1
  store i64 %59, i64* %12, align 8
  br label %21, !llvm.loop !28

60:                                               ; preds = %21
  store i32 1, i32* %6, align 4
  br label %61

61:                                               ; preds = %60, %55
  %62 = load i32, i32* %6, align 4
  ret i32 %62
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { argmemonly nofree nounwind willreturn writeonly }
attributes #2 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="64" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { argmemonly nofree nounwind willreturn }
attributes #5 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 7, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 1}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
!10 = distinct !{!10, !6}
!11 = distinct !{!11, !6}
!12 = distinct !{!12, !6}
!13 = distinct !{!13, !6}
!14 = distinct !{!14, !6}
!15 = distinct !{!15, !6}
!16 = distinct !{!16, !6}
!17 = distinct !{!17, !6}
!18 = distinct !{!18, !6}
!19 = distinct !{!19, !6}
!20 = distinct !{!20, !6}
!21 = distinct !{!21, !6}
!22 = distinct !{!22, !6}
!23 = distinct !{!23, !6}
!24 = distinct !{!24, !6}
!25 = distinct !{!25, !6}
!26 = distinct !{!26, !6}
!27 = distinct !{!27, !6}
!28 = distinct !{!28, !6}
